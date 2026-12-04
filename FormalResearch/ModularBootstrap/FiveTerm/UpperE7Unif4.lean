module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7BodyEsm
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif2
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif3

/-!
# FIVE-U package E7, part 74: uniform-radius versions of the radius feeders of `e7_assembly` and `e7_hb3`

Each `_unif` lemma here takes its window radius from the absolute lemmas of `UpperE7Unif` (`tauHat_lip_unif`,
`sigmaHat_window_unif`, ...) and quantifies it before `P`; only the thresholds `c_1` depend on `P`.  The proofs are the
original ones with the absolute facts moved before `intro P`.

* `tauHat_sub_ge_unif` (radius of `tauHat_sub_ge`);
* `tauHat_deriv_upper_unif` (radius of `tauHat_deriv_upper`);
* `sigmaHat_le_iff_unif` (radius of `sigmaHat_le_iff`).

Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open Finset Real

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm.UpperE8

/-- **Uniform derivative envelope of `XiDet`.**  The radius is absolute; `C`, `c_1` depend on `P`. -/
theorem xiDet_deriv_envelope_unif : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : UpperParams, ∃ C c1 : ℝ, 0 < C ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (k : ℕ) (y : ℝ), y ∈ Icc (xiStar - ρ) (xiStar + 2) →
      chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ) (xiStar + 2) →
      y ≠ chiTilde P.toCutoffParams c (k : ℝ) → 0 < epsPrime P c k → epsPrime P c k ≤ 1 / 8 →
      DifferentiableAt ℝ (XiDet P c k) y ∧
        |deriv (XiDet P c k) y| ≤
          C * (epsPrime P c k ^ 2 / ((y - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2 + epsPrime P c k ^ 2)) := by
  obtain ⟨ρ1, M, hρ1, hρ1ξ, hM, hlipU⟩ := tauHat_lip_unif
  obtain ⟨ρ2, hρ2, hρ2ξ, hupU⟩ := tauHat_deriv_upper_unif
  obtain ⟨ρ3, hρ3, hρ3ξ, hgeU⟩ := tauHat_sub_ge_unif
  have hxs := xiStar_pos
  have hpi0 := Real.pi_pos
  set ρ := min (min ρ1 ρ2) (min ρ3 (min (xiStar / 2) 1)) with hρdef
  have hρ0 : 0 < ρ := lt_min (lt_min hρ1 hρ2) (lt_min hρ3 (lt_min (by linarith) one_pos))
  have hρ1' : ρ ≤ ρ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2' : ρ ≤ ρ2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3' : ρ ≤ ρ3 := (min_le_right _ _).trans (min_le_left _ _)
  have hρh : ρ ≤ xiStar / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ1l : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, hρ0, lt_of_le_of_lt hρ1' hρ1ξ, fun P => ?_⟩
  obtain ⟨c1a, hc1a, hlip⟩ := hlipU P.toCutoffParams
  obtain ⟨B, c1b, hB, hc1b, hup⟩ := hupU P.toCutoffParams
  obtain ⟨c1c, hc1c, hge⟩ := hgeU P.toCutoffParams
  set d0 : ℝ := min (1 / 12) (1 / (8 * M)) with hd0
  have hd0p : 0 < d0 := lt_min (by norm_num) (by positivity)
  have hd01 : d0 ≤ 1 / 12 := min_le_left _ _
  have hd0M : 4 * M * d0 ≤ 1 / 2 := by
    have : d0 ≤ 1 / (8 * M) := min_le_right _ _
    calc 4 * M * d0 ≤ 4 * M * (1 / (8 * M)) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  set b0 : ℝ := π * xiStar / 2 with hb0
  have hb0p : 0 < b0 := by positivity
  set Cb : ℝ := π / 2 * 1500 * (1 / b0 ^ 3 + 1) with hCb
  have hCb0 : 0 < Cb := by positivity
  set Cn : ℝ := (3 + 192 * (4 * M)) + Cb * 3 with hCn
  set Cf : ℝ := 10 * (12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3) with hCf
  have hCf0 : 0 < Cf := by positivity
  refine ⟨Cn + Cf, max c1a (max c1b c1c), by positivity,
    le_trans hc1a (le_max_left _ _), fun c hc k y hy hχ hne he0 he8 => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcb : c1b ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcc : c1c ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc0 : 0 < c := by linarith [le_trans hc1a hca]
  set χ := chiTilde P.toCutoffParams c (k : ℝ) with hχdef
  set e := epsPrime P c k with hedef
  have hy1 : y ∈ Icc (xiStar - ρ1) (xiStar + 2) := ⟨by linarith [hy.1], hy.2⟩
  have hy2 : y ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hy.1], hy.2⟩
  have hy3 : y ∈ Icc (xiStar - ρ3) (xiStar + 2) := ⟨by linarith [hy.1], hy.2⟩
  have hχ1 : χ ∈ Icc (xiStar - ρ1) (xiStar + 2) := ⟨by linarith [hχ.1], hχ.2⟩
  have hχ2 : χ ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hχ.1], hχ.2⟩
  have hχ3 : χ ∈ Icc (xiStar - ρ3) (xiStar + 2) := ⟨by linarith [hχ.1], hχ.2⟩
  have hy0 : 0 < y := by linarith [hy.1]
  have hχ0 : 0 < χ := by linarith [hχ.1]
  set d := y - χ with hd
  have hdne : d ≠ 0 := sub_ne_zero.mpr hne
  have hdp : 0 < |d| := abs_pos.mpr hdne
  obtain ⟨hdiffy, -, hlipy⟩ := hlip c hca y hy1
  obtain ⟨hdiffχ, hT0, -⟩ := hlip c hca χ hχ1
  have hTd : HasDerivAt (tauHat P.toCutoffParams c) (deriv (tauHat P.toCutoffParams c) y) y := hdiffy.hasDerivAt
  have hDge : |d| / 4 ≤ |dHat P c k y| := by unfold dHat; exact hge c hcc y hy3 χ hχ3
  have hD0 : dHat P c k y ≠ 0 := by
    intro h; rw [h, abs_zero] at hDge; linarith
  have he4 : |e| ≤ 1 / 4 := by rw [abs_of_pos he0]; linarith
  have hder := xiDet_hasDerivAt P c k hy0.le hχ0.le hne he4 hTd hD0
  refine ⟨hder.differentiableAt, ?_⟩
  have hX : 0 ≤ e ^ 2 / (d ^ 2 + e ^ 2) := by positivity
  have hden : 0 < d ^ 2 + e ^ 2 := by positivity
  have hdw : |d| ≤ 3 := by
    rw [hd, abs_le]; constructor <;> linarith [hy.1, hy.2, hχ.1, hχ.2]
  have hCnX : 0 ≤ Cn * (e ^ 2 / (d ^ 2 + e ^ 2)) := by positivity
  have hCfX : 0 ≤ Cf * (e ^ 2 / (d ^ 2 + e ^ 2)) := by positivity
  rcases le_or_gt |d| d0 with hnear | hfar
  · -- near
    rw [hder.deriv]
    have hsub : uIcc y χ ⊆ Icc (xiStar - ρ1) (xiStar + 2) := Set.uIcc_subset_Icc hy1 hχ1
    have hdt : ∀ t ∈ uIcc y χ, DifferentiableAt ℝ (tauHat P.toCutoffParams c) t :=
      fun t ht => (hlip c hca t (hsub ht)).1
    have hlt : ∀ t ∈ uIcc y χ, |deriv (tauHat P.toCutoffParams c) t - deriv (tauHat P.toCutoffParams c) χ| ≤
        M * |y - χ| := by
      intro t ht
      refine ((hlip c hca t (hsub ht)).2.2 χ hχ1).trans ?_
      have h1 : |t - χ| ≤ |y - χ| := by
        rw [abs_sub_comm t, abs_sub_comm y]; exact Set.abs_sub_right_of_mem_uIcc ht
      exact mul_le_mul_of_nonneg_left h1 hM.le
    have hmv := mvt_lin hdt hlt
    have hTl : |deriv (tauHat P.toCutoffParams c) y - deriv (tauHat P.toCutoffParams c) χ| ≤ M * |d| :=
      hlipy χ hχ1
    obtain ⟨hs1, hs2, -⟩ := s_bounds he0 he8
    have hnear' := env_near (d := d) (e := e) (T0 := deriv (tauHat P.toCutoffParams c) χ)
      (T := deriv (tauHat P.toCutoffParams c) y) (Dh := dHat P c k y) (M := M) he0 he8 hdne
      (hnear.trans hd01) hT0 hTl (by unfold dHat; rw [hd]; convert hmv using 2) hM.le
      (by nlinarith [mul_pos hM hdp]) hs1 hs2
    rw [epsTil_eq P hc0 k]
    obtain ⟨-, hs2', hxx⟩ := s_bounds he0 he8
    set s0 := sin (π * e / 2) ^ 2 with hs0def
    have hs0nn : 0 ≤ s0 := sq_nonneg _
    have hs0h : s0 ≤ 1 / 2 := by linarith
    have hs03 : s0 ≤ 3 * e ^ 2 := sin_sq_le_three he0 he8
    have hbpos : b0 ≤ π * (y + χ) / 2 := by
      rw [hb0]; have : xiStar ≤ y + χ := by linarith [hy.1, hχ.1]
      have := mul_le_mul_of_nonneg_left this hpi0.le
      linarith
    have hb2 : |π / 2 * ddDetune s0 (π * (y + χ) / 2)| ≤ Cb * s0 :=
      b_term_bound hs0nn hs0h hb0p hbpos
    have hs0X : s0 ≤ 3 * (e ^ 2 / (d ^ 2 + e ^ 2)) := by
      have := sq_le_div (sq_add_le_one hnear hd01 he0 he8) hden
      linarith
    have e1 : π / 2 * (ddDetune s0 (π * d / 2) + ddDetune s0 (π * (y + χ) / 2)) -
        (-2 * (deriv (tauHat P.toCutoffParams c) χ * e) ^ 2 * deriv (tauHat P.toCutoffParams c) y /
          (dHat P c k y * (dHat P c k y ^ 2 + (deriv (tauHat P.toCutoffParams c) χ * e) ^ 2))) =
        (π / 2 * ddDetune s0 (π * d / 2) - (-2 * (deriv (tauHat P.toCutoffParams c) χ * e) ^ 2 *
          deriv (tauHat P.toCutoffParams c) y /
          (dHat P c k y * (dHat P c k y ^ 2 + (deriv (tauHat P.toCutoffParams c) χ * e) ^ 2)))) +
        π / 2 * ddDetune s0 (π * (y + χ) / 2) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have := add_le_add hnear' hb2
    refine this.trans ?_
    have h3 : Cb * s0 ≤ Cb * (3 * (e ^ 2 / (d ^ 2 + e ^ 2))) := mul_le_mul_of_nonneg_left hs0X hCb0.le
    calc _ ≤ (3 + 192 * (4 * M)) * (e ^ 2 / (d ^ 2 + e ^ 2)) + Cb * (3 * (e ^ 2 / (d ^ 2 + e ^ 2))) :=
          add_le_add_right h3 _ |> fun h => by linarith [h]
      _ = Cn * (e ^ 2 / (d ^ 2 + e ^ 2)) := by rw [hCn]; ring
      _ ≤ (Cn + Cf) * (e ^ 2 / (d ^ 2 + e ^ 2)) := by
          have h := add_mul Cn Cf (e ^ 2 / (d ^ 2 + e ^ 2))
          rw [h]; exact le_add_of_nonneg_right hCfX
  · -- far
    have hb := xiDet_deriv_bound P c k hy0.le hχ0.le hne he4 hTd hD0
    rw [epsTil_eq P hc0 k] at hb
    obtain ⟨-, hTy, hTyB⟩ := hup c hcb y hy2
    obtain ⟨-, hT0', hT0B⟩ := hup c hcb χ hχ2
    set T0 := deriv (tauHat P.toCutoffParams c) χ
    set T := deriv (tauHat P.toCutoffParams c) y
    have hfe := far_bound he0 hd0p hfar hDge hT0' hT0B hTy hTyB hB.le hb
    have hsq : e ^ 2 ≤ 10 * (e ^ 2 / (d ^ 2 + e ^ 2)) := sq_le_ten hdw he8 hden he0
    have hCfe : 0 ≤ 12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3 := by positivity
    calc _ ≤ (12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3) * e ^ 2 := hfe
      _ ≤ (12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3) * (10 * (e ^ 2 / (d ^ 2 + e ^ 2))) :=
          mul_le_mul_of_nonneg_left hsq hCfe
      _ = Cf * (e ^ 2 / (d ^ 2 + e ^ 2)) := by rw [hCf]; ring
      _ ≤ (Cn + Cf) * (e ^ 2 / (d ^ 2 + e ^ 2)) := by
          have h := add_mul Cn Cf (e ^ 2 / (d ^ 2 + e ^ 2))
          rw [h]; exact le_add_of_nonneg_left (by positivity)


/-- **Uniform far-tail bound on the left of `ξ_*`.**  The radius is absolute; `C`, `c_1` depend on `P`, `ν`, `Ce`. -/
theorem xiDet_far_tail_left_unif : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ (P : UpperParams) (hν : P.ν0 ≤ kTip / 10)
    (Ce : ℝ), ∃ C c1 : ℝ, 0 < C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c) →
      ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xiStar →
        ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDet P c k x - XiDet P c k xiStar| ≤
          C * ((xiStar - x) * lam c) := by
  obtain ⟨ρ, hρ, hρξ, envU⟩ := xiDet_deriv_envelope_unif
  refine ⟨ρ, hρ, hρξ, fun P hν Ce => ?_⟩
  obtain ⟨Ce', c1e, hCe', hc1e, henv⟩ := envU P
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsite⟩ := xiDet_site_data P hν (Ce := Ce)
  have hxs := xiStar_pos
  set K1 : ℝ := 16 * Ce' * E * (3 * Lc / 4) ^ 2 / 9 with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨4 * K1 + 1, max c1e c1s, by positivity, le_trans hc1e (le_max_left _ _),
    fun c hc H1 H2 H3 x hx0 hx1 => ?_⟩
  have hce : c1e ≤ c := (le_max_left _ _).trans hc
  have hcs : c1s ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [le_trans hc1e hce]
  obtain ⟨hlam1, hs⟩ := hsite c hcs H1 H2 H3
  have hl0 : 0 < lam c := lam_pos7 hc0
  have hxxs : 0 ≤ xiStar - x := by linarith
  have hper : ∀ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
      |XiDet P c k x - XiDet P c k xiStar| ≤ (xiStar - x) * (K1 * lam c * (k : ℝ) ^ (-(4 / 3) : ℝ)) := by
    intro k hk
    obtain ⟨hk2, hk2N⟩ := Finset.mem_Icc.1 hk
    have hkp : 0 < (k : ℝ) := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
                                 linarith
    obtain ⟨hχk, hgapk, hε0, hε8, hεE, -⟩ := hs k hk2 hk2N
    obtain ⟨q, hq, hq3, hq1, hq2, hq4⟩ := rpow_cube_data hkp
    rw [hq2] at hgapk
    have hm : ∀ y ∈ Icc x xiStar, 3 * lam c * q ^ 2 / (4 * (3 * Lc / 4)) ≤
        |y - chiTilde P.toCutoffParams c (k : ℝ)| := by
      intro y hy
      have e1 : 3 * lam c * q ^ 2 / (4 * (3 * Lc / 4)) = lam c * q ^ 2 / Lc := by field_simp
      rw [e1]
      refine hgapk.trans ?_
      rw [abs_sub_comm, le_abs]; left; linarith [hy.2]
    have hmpos : 0 < 3 * lam c * q ^ 2 / (4 * (3 * Lc / 4)) := by positivity
    have hchi : chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ) (xiStar + 2) :=
      ⟨by linarith [hχk.1], by linarith [hχk.2]⟩
    have hpt : ∀ y ∈ Icc x xiStar, DifferentiableAt ℝ (XiDet P c k) y ∧
        |deriv (XiDet P c k) y| ≤ Ce' * (epsPrime P c k ^ 2 / (3 * lam c * q ^ 2 / (4 * (3 * Lc / 4))) ^ 2) := by
      intro y hy
      have hyw : y ∈ Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hym := hm y hy
      have hyne : y ≠ chiTilde P.toCutoffParams c (k : ℝ) := by
        intro h; rw [h, sub_self, abs_zero] at hym; linarith
      obtain ⟨hd, hb⟩ := henv c hce k y hyw hchi hyne hε0 hε8
      refine ⟨hd, hb.trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ hCe'.le
      have hme : (3 * lam c * q ^ 2 / (4 * (3 * Lc / 4))) ^ 2 ≤ (y - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2 := by
        rw [← sq_abs (y - _)]; gcongr
      calc epsPrime P c k ^ 2 / ((y - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2 + epsPrime P c k ^ 2)
          ≤ epsPrime P c k ^ 2 / (y - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2 := by
            apply div_le_div_of_nonneg_left (sq_nonneg _) (lt_of_lt_of_le (by positivity) hme) (by linarith [sq_nonneg (epsPrime P c k)])
        _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hme
    have hmv := mvt_of_deriv_le hx1 (fun y hy => (hpt y hy).1) (fun y hy => (hpt y hy).2)
    have hmv' := (abs_sub_comm (XiDet P c k x) (XiDet P c k xiStar)).le.trans hmv
    refine hmv'.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hxxs
    rw [hq4]
    have := far_arith hCe'.le hE (by positivity : 0 < 3 * Lc / 4) hl0 hq hεE
    calc _ ≤ _ := this
      _ = _ := by rw [hK1]; ring
  have htail := tail_rpow43 1 (2 * Nsplit P.toCutoffParams c)
  have hIcc : Finset.Icc 2 (2 * Nsplit P.toCutoffParams c) = Finset.Icc (1 + 1) (2 * Nsplit P.toCutoffParams c) := rfl
  have h2 : (2 : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  calc _ ≤ ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
        (xiStar - x) * (K1 * lam c * (k : ℝ) ^ (-(4 / 3) : ℝ)) := Finset.sum_le_sum hper
    _ = (xiStar - x) * (K1 * lam c) * ∑ k ∈ Finset.Icc (1 + 1) (2 * Nsplit P.toCutoffParams c),
        (k : ℝ) ^ (-(4 / 3) : ℝ) := by
        rw [hIcc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (xiStar - x) * (K1 * lam c) * (4 * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine htail.trans ?_
        norm_num
        exact h2
    _ = (4 * K1) * ((xiStar - x) * lam c) := by ring
    _ ≤ (4 * K1 + 1) * ((xiStar - x) * lam c) := by
        have : 0 ≤ (xiStar - x) * lam c := by positivity
        nlinarith


/-- **Uniform left-tail comparison of `σ̂`.**  The radius is absolute; `c_1` depends on `P`. -/
theorem xiStar_sub_x_le_unif : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xiStar → xiStar - x ≤ 4 * lam c * (sigmaHat P c xiStar - sigmaHat P c x) := by
  obtain ⟨ρ, hρ, hρξ, hmonoU⟩ := sigmaHat_le_iff_unif
  obtain ⟨ρ2, hρ2, hρ2ξ, hgeU⟩ := tauHat_sub_ge_unif
  refine ⟨min ρ ρ2, lt_min hρ hρ2, lt_of_le_of_lt (min_le_left _ _) hρξ, fun P => ?_⟩
  obtain ⟨c1m, hc1m, hmono⟩ := hmonoU P
  obtain ⟨c12, hc12, hge⟩ := hgeU P
  refine ⟨max c1m c12, le_trans hc1m (le_max_left _ _),
    fun c hc x hx1 hx2 => ?_⟩
  have hc0 : 0 < c := by linarith [le_max_right c1m c12, hc12]
  have hl0 := lam_pos7 hc0
  have hm1 : min ρ ρ2 ≤ ρ := min_le_left _ _
  have hm2 : min ρ ρ2 ≤ ρ2 := min_le_right _ _
  have hxw : x ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hxw2 : x ∈ Set.Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hsw : xiStar ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hsw2 : xiStar ∈ Set.Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hm := (hmono c ((le_max_left _ _).trans hc) _ hxw xiStar hsw).1 hx2
  have h4 := hge c ((le_max_right _ _).trans hc) xiStar hsw2 x hxw2
  have ht : tauHat P c x ≤ tauHat P c xiStar := by
    unfold sigmaHat at hm
    exact (div_le_div_iff_of_pos_right hl0).1 hm
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h4
  unfold sigmaHat
  have : 4 * lam c * (tauHat P c xiStar / lam c - tauHat P c x / lam c) = 4 * (tauHat P c xiStar - tauHat P c x) := by
    field_simp
  rw [this]
  linarith


/-- **Uniform lobe bound for `XiDet` differences.**  The radius is absolute; `A`, `c_1` depend on `P`, `ν`, `Ce`. -/
theorem xiDet_diff_lobe_unif : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce : ℝ),
    ∃ A c1 : ℝ, 0 ≤ A ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xiStar →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k x -
            ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k xiStar| ≤
          A * lam c ^ 2 * (1 + |sigmaHat P.toCutoffParams c x|) := by
  obtain ⟨ρl, hρl, hρlξ, farU⟩ := xiDet_far_tail_left_unif
  obtain ⟨ρx, hρx, hρxξ, xsU⟩ := xiStar_sub_x_le_unif
  refine ⟨min ρl ρx, lt_min hρl hρx, lt_of_le_of_lt (min_le_left _ _) hρlξ, fun P hν Ce => ?_⟩
  have hκ := kappaComb_pos
  obtain ⟨Cl, c1l, hCl, hc1l, hleft⟩ := farU P hν Ce
  obtain ⟨c1x, hc1x, hxs⟩ := xsU P.toCutoffParams
  obtain ⟨c1a, hc1a, ha⟩ := airyArg_xiStar_le P.toCutoffParams
  refine ⟨4 * Cl * (1 / kappaComb + 1), max (max c1l c1x) c1a, by positivity,
    le_trans hc1l ((le_max_left _ _).trans (le_max_left _ _)), fun c hc hH x hx1 hx2 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcl, hcx⟩, hca⟩ := hc
  have hc0 : 0 < c := by linarith [le_trans hc1l hcl]
  have hl0 := lam_pos7 hc0
  have hm1 : min ρl ρx ≤ ρl := min_le_left _ _
  have hm2 : min ρl ρx ≤ ρx := min_le_right _ _
  have h1 := hleft c hcl hH.1 hH.2.1 hH.2.2 x (by linarith) hx2
  have h2 := hxs c hcx x (by linarith) hx2
  have h3 : -(1 / kappaComb) ≤ sigmaHat P.toCutoffParams c xiStar := by
    have h2 : -(1 : ℝ) ≤ kappaComb * sigmaHat P.toCutoffParams c xiStar := (abs_le.1 (ha c hca)).1
    have h3 : -(1 / kappaComb) = (-1) / kappaComb := by ring
    rw [h3, div_le_iff₀ hκ]; linarith
  have h4 : sigmaHat P.toCutoffParams c xiStar ≤ 1 / kappaComb := by
    have h2 : kappaComb * sigmaHat P.toCutoffParams c xiStar ≤ 1 := (abs_le.1 (ha c hca)).2
    rw [le_div_iff₀ hκ]; linarith
  have habs := le_abs_self (-(sigmaHat P.toCutoffParams c x))
  have habs0 := abs_nonneg (sigmaHat P.toCutoffParams c x)
  rw [abs_neg] at habs
  have h5 : sigmaHat P.toCutoffParams c xiStar - sigmaHat P.toCutoffParams c x ≤
      (1 / kappaComb + 1) * (1 + |sigmaHat P.toCutoffParams c x|) := by
    have : 0 < 1 / kappaComb := by positivity
    nlinarith only [h4, habs, habs0, this]
  have hx0 : 0 ≤ xiStar - x := by linarith
  have h6 : (xiStar - x) * lam c ≤ 4 * lam c ^ 2 * ((1 / kappaComb + 1) * (1 + |sigmaHat P.toCutoffParams c x|)) := by
    have e1 := mul_le_mul_of_nonneg_right h2 hl0.le
    have e2 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 4 * lam c ^ 2)
    have e3 : 4 * lam c * (sigmaHat P.toCutoffParams c xiStar - sigmaHat P.toCutoffParams c x) * lam c =
        4 * lam c ^ 2 * (sigmaHat P.toCutoffParams c xiStar - sigmaHat P.toCutoffParams c x) := by ring
    linarith only [e1, e2, e3]
  have hsum : |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k x -
        ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k xiStar| ≤
      ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDet P c k x - XiDet P c k xiStar| := by
    rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
  refine hsum.trans (h1.trans ?_)
  calc Cl * ((xiStar - x) * lam c) ≤ Cl * (4 * lam c ^ 2 * ((1 / kappaComb + 1) * (1 + |sigmaHat P.toCutoffParams c x|))) :=
        mul_le_mul_of_nonneg_left h6 hCl.le
    _ = _ := by ring


/-- **Uniform below-window sum of `XiDet`.**  The radius is absolute (from `xiDet_site_le_unif`); `C`, `c_1` depend on `P`, `ν`, `Ce`. -/
theorem xiDet_sum_below_unif : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce : ℝ),
    ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c) →
      ∀ x : ℝ, x ∈ Set.Icc (xiStar - ρ) (xiStar + 1) → x ≤ chiTilde P.toCutoffParams c (3 / 2 : ℝ) →
        ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDet P c k x| ≤ C / c := by
  obtain ⟨ρ, Cs, hρ, hρξ, hCs, siteU⟩ := xiDet_site_le_unif
  refine ⟨ρ, hρ, hρξ, fun P hν Ce => ?_⟩
  obtain ⟨c1s, hc1s, hsite⟩ := siteU P
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gap P.toCutoffParams hν
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  have hν0 := P.ν0_pos
  set K : ℝ := 4 * Lg with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨Ca, hCa, hsum⟩ := xiStar_sum_arith (ν := 2 * P.ν0)
    (a := Cs * E + Cs * B ^ 2 * E ^ 2 * K ^ 2) (b := Cs * B ^ 2 * E * K) (by positivity) (by positivity) (by positivity)
  refine ⟨Ca, max (max c1s c1l) (max c1sd (2 / P.ν0)), hCa,
    le_trans hc1s ((le_max_left _ _).trans (le_max_left _ _)), fun c hc hE1 hCe hlow x hx hxle => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcs, hcl⟩, hcsd, hcν⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1s hcs
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  obtain ⟨hl1, hdata⟩ := hsd c hcsd hE1 hCe hlow
  set Ns := Nsplit P.toCutoffParams c with hNs
  have hNge := nsplit_ge P.toCutoffParams hcν
  have hNs1 : 1 ≤ Ns := by exact_mod_cast hNge.1
  have hNle : (Ns : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hidx : 2 * Ns - 1 + 1 = 2 * Ns := by omega
  rw [← hidx]
  refine hsum hc1 (N := 2 * Ns - 1) ?_ _ (fun k hk2 hk1 => ?_)
  · have : ((2 * Ns - 1 : ℕ) : ℝ) ≤ 2 * Ns := by
      have : 2 * Ns - 1 ≤ 2 * Ns := Nat.sub_le _ _
      exact_mod_cast this
    linarith
  have hk2N : k ≤ 2 * Ns := by omega
  obtain ⟨hy, -, he0, he8, he2, het⟩ := hdata k hk2 hk2N
  set y := chiTilde P.toCutoffParams c (k : ℝ) with hydef
  have hkpos : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hu : 1 ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hkN : (k : ℝ) ≤ 2 * Ns := by exact_mod_cast hk2N
  -- the gap
  have hg := hgap c hcl (3 / 2 : ℝ) (k : ℝ) (by norm_num) (by linarith) hkN
  have hq3 : 0 < (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hcube : (k : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) = k := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hdlow : lam c * (k : ℝ) ^ (2 / 3 : ℝ) / K ≤ y - x := by
    rw [div_le_iff₀ hK0]
    have h1 : y - chiTilde P.toCutoffParams c (3 / 2 : ℝ) ≤ y - x := by linarith
    have h2 : lam c * ((k : ℝ) - 3 / 2) ≤ Lg * (k : ℝ) ^ (1 / 3 : ℝ) * (y - x) := by
      refine hg.trans ?_
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    -- λ k^{2/3} (4 Lg) ... : multiply by k^{2/3}
    have h3 : lam c * ((k : ℝ) / 4) ≤ Lg * (k : ℝ) ^ (1 / 3 : ℝ) * (y - x) := by
      refine le_trans (mul_le_mul_of_nonneg_left (by linarith) hl0.le) h2
    have h4 : lam c * (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) ≤ (y - x) * (K * (k : ℝ) ^ (1 / 3 : ℝ)) := by
      have e1 : lam c * (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) = lam c * k := by
        rw [mul_assoc, mul_comm ((k : ℝ) ^ (2 / 3 : ℝ)), hcube]
      rw [e1, hK]
      nlinarith only [h3]
    exact le_of_mul_le_mul_right (by linarith [h4, mul_comm (y - x) (K * (k : ℝ) ^ (1 / 3 : ℝ))] : lam c * (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) ≤ (y - x) * K * (k : ℝ) ^ (1 / 3 : ℝ)) hq3
  have hd0 : 0 < y - x := lt_of_lt_of_le (by positivity) hdlow
  have hxne : x ≠ y := by intro h; linarith
  have hab : |x - y| = y - x := by rw [abs_sub_comm]; exact abs_of_pos hd0
  have hT := hsite c hcs (k := k) (x := x) ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hxne he0 he8
  rw [hab] at hT
  have hsq : (x - y) ^ 2 = (y - x) ^ 2 := by ring
  rw [hsq] at hT
  have hexp : Real.exp (-π * (y - x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith only [Real.pi_pos, hd0]
  have hT' : |XiDet P c k x| ≤ Cs * epsPrime P c k ^ 2 + Cs * ((y - x) + epsPrime P c k ^ 2) *
      (epsTil P c k ^ 2 / (y - x) ^ 2) := by
    refine hT.trans ?_
    have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ Cs * epsPrime P c k ^ 2)
    nlinarith only [this]
  have := site_arith (C := Cs) (E := E) (B := B) (K := K) (l := lam c) (u := (k : ℝ) ^ (2 / 3 : ℝ))
    (d := y - x) (e := epsPrime P c k) (et := epsTil P c k) hCs.le hE hB hK0 hl0 hl1 hu hdlow he2 het hT'
  rw [Real.rpow_neg (by positivity)]
  exact this


/-- **Uniform window sum of `XiDet`.**  The radius is absolute; `Km`, `νs`, `C`, `c_1` as in `xiDet_sum_window`. -/
theorem xiDet_sum_window_unif : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧
    ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c → ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xsplit P.toCutoffParams c →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → x ≠ chiTilde P.toCutoffParams c k) →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k x| ≤
          C * (lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) := by
  obtain ⟨νs, hνs, hνs10, Km, htot⟩ := xiDet_cell_total
  obtain ⟨ρb, hρb, hρbξ, sbU⟩ := xiDet_sum_below_unif
  obtain ⟨ρs, hρs, hρsξ, sigU⟩ := sigmaHat_le_iff_unif
  refine ⟨νs, hνs, hνs10, Km, ρb, hρb, hρbξ, fun P hP hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  obtain ⟨Ct, c1t, hCt, hc1t, ht⟩ := htot P hP hK hCI Ce
  obtain ⟨Cb, c1b, hCb, hc1b, hb⟩ := sbU P hν Ce
  obtain ⟨Cσ, c1σ, hCσ, hc1σ, hσ⟩ := sigmaHat_cell_le P.toCutoffParams hν
  obtain ⟨c1s, hc1s, hsig⟩ := sigU P.toCutoffParams
  obtain ⟨c1R, hc1R, hSr⟩ := UpperE1.S_range P.toCutoffParams
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivs P.toCutoffParams hν
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gap P.toCutoffParams hν
  have hp0 : 0 ≤ (1 + Cσ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  refine ⟨Cb + Ct * (1 + Cσ) ^ (1 / 2 : ℝ) + Ct,
    max (max (max c1t c1b) (max c1σ c1s)) (max (max c1R c1T) (max c1l (4 / P.ν0))), by positivity, ?_, ?_⟩
  · have := le_max_left c1t c1b
    have := le_max_left (max c1t c1b) (max c1σ c1s)
    have := le_max_left (max (max c1t c1b) (max c1σ c1s)) (max (max c1R c1T) (max c1l (4 / P.ν0)))
    linarith
  intro c hc hH x hxlo hxhi hxs
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hct, hcb⟩, hcσ, hcs⟩, ⟨hcR, hcT⟩, hcl, hcν⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1t hct
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  obtain ⟨hE1, hCe, hlow⟩ := hH
  set N := Nsplit P.toCutoffParams c with hN
  have hcN : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hN4 : (2 : ℝ) ≤ N := by
    have : 4 ≤ P.ν0 * c := by rwa [div_le_iff₀ hν0, mul_comm] at hcν
    linarith [hNge.2]
  have hN2 : 2 ≤ N := by exact_mod_cast hN4
  have hNle : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hr0 : 0 ≤ c⁻¹ := by positivity
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hKc : 0 < Kw / c := by positivity
  have hchi : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * N →
      xiStar < chiTilde P.toCutoffParams c a ∧ chiTilde P.toCutoffParams c a ≤ xiStar + 1 ∧
        tauHat P.toCutoffParams c (chiTilde P.toCutoffParams c a) = Sfun P.toCutoffParams c a := fun a h1 h2 => by
    obtain ⟨h, h', h'', -⟩ := hk' a h1 h2
    exact ⟨by linarith, h', h''⟩
  by_cases hlob : x ≤ chiTilde P.toCutoffParams c (3 / 2 : ℝ)
  · have h3 := hchi (3 / 2 : ℝ) (by norm_num) (by linarith)
    have hbb0 := hb c hcb hE1 hCe hlow x ⟨hxlo, by linarith [h3.2.1]⟩ hlob
    have hbb : |∑ k ∈ Icc 2 (2 * N), XiDet P c k x| ≤ Cb / c := (abs_sum_le_sum_abs _ _).trans hbb0
    have e : Cb / c = Cb * c⁻¹ := div_eq_mul_inv _ _
    rw [e] at hbb
    have hq : 0 ≤ lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) := by positivity
    have hfin : Cb * c⁻¹ ≤ (Cb + Ct * (1 + Cσ) ^ (1 / 2 : ℝ) + Ct) * (lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) := by
      nlinarith only [mul_nonneg hCb hq, mul_nonneg (mul_nonneg hCt hp0) hq, mul_nonneg hCt hq,
        mul_nonneg (mul_nonneg hCt hp0) hr0, mul_nonneg hCt hr0, hCb, hr0, hq, hbb]
    linarith [hbb, hfin]
  · push Not at hlob
    -- x ≤ χ̃(N + 1/2)
    have hxN : x ≤ chiTilde P.toCutoffParams c ((N : ℝ) + 1 / 2) := by
      have hg := hgap c hcl (N : ℝ) ((N : ℝ) + 1 / 2) (by linarith) (by linarith) (by linarith)
      have hβ : 0 < Lg * ((N : ℝ) + 1 / 2) ^ (1 / 3 : ℝ) := mul_pos hLg (Real.rpow_pos_of_pos (by linarith) _)
      have hpos : 0 < lam c * (((N : ℝ) + 1 / 2) - N) := mul_pos hl0 (by linarith)
      have : 0 < chiTilde P.toCutoffParams c ((N : ℝ) + 1 / 2) - chiTilde P.toCutoffParams c (N : ℝ) := by
        by_contra hneg
        push Not at hneg
        nlinarith only [hg, hpos, hβ, mul_nonneg hβ.le (neg_nonneg.2 hneg)]
      have hx' : x ≤ chiTilde P.toCutoffParams c (N : ℝ) := hxhi
      linarith
    obtain ⟨n, hn2, hnN, hL, hR⟩ := cell_index (chiTilde P.toCutoffParams c) N hN2 x hlob.le hxN
    have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hT := ht c hct ⟨hE1, hCe, hlow⟩ n x hn2 hnN (hxs n hn2 (by omega)) hL hR
    have hs := hσ c hcσ n hn2 (by linarith) x hL hR
    -- σ̂ x ≥ 0
    have hy1 := hchi ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
    have hSpos : 0 < Sfun P.toCutoffParams c ((n : ℝ) - 1 / 2) := by
      have hac : (n : ℝ) - 1 / 2 ≤ kTip / 4 * c := by
        have := mul_le_mul_of_nonneg_right hν hc0.le
        nlinarith only [hnr, hNle, this, hc0, hk]
      have := (hSr c hcR ((n : ℝ) - 1 / 2) (by linarith) hac).1
      linarith
    have hsg : 0 ≤ sigmaHat P.toCutoffParams c x := by
      have h := (hsig c hcs (chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2))
        ⟨by linarith [hy1.1, hρs], by linarith [hy1.2.1]⟩ x ⟨by linarith [hy1.1, hρs, hL], by linarith [hy1.1, hL, hR, (hchi ((n : ℝ) + 1 / 2) (by linarith) (by linarith)).2.1]⟩).1 hL
      have e : sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2)) =
          Sfun P.toCutoffParams c ((n : ℝ) - 1 / 2) / lam c := by
        unfold sigmaHat; rw [hy1.2.2]
      rw [e] at h
      exact le_trans (div_nonneg hSpos.le hl0.le) h
    have hpc := pow_conv (n := n) (s := sigmaHat P.toCutoffParams c x) (Cσ := Cσ) (by linarith) hCσ hsg hs
    rw [abs_of_nonneg hsg]
    set q := (1 + sigmaHat P.toCutoffParams c x) ^ (-(1 / 2) : ℝ) with hq
    have hq0 : 0 ≤ q := Real.rpow_nonneg (by linarith) _
    have h1 : lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ (1 + Cσ) ^ (1 / 2 : ℝ) * (lam c * q) := by
      have := mul_le_mul_of_nonneg_left hpc hl0.le
      nlinarith only [this]
    have hlq : 0 ≤ lam c * q := by positivity
    calc _ ≤ Ct * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := hT
      _ ≤ Ct * ((1 + Cσ) ^ (1 / 2 : ℝ) * (lam c * q) + c⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hCt
      _ ≤ _ := by
        nlinarith only [mul_nonneg hCb hlq, mul_nonneg hCb hr0, mul_nonneg (mul_nonneg hCt hp0) hlq,
          mul_nonneg hCt hlq, mul_nonneg hCt hr0, mul_nonneg (mul_nonneg hCt hp0) hr0]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_deriv_envelope_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_deriv_envelope_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_far_tail_left_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_far_tail_left_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiStar_sub_x_le_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiStar_sub_x_le_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_diff_lobe_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_diff_lobe_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_sum_below_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_sum_below_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_sum_window_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_sum_window_unif

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Uniform left-tail comparison of `σ̂`.**  The radius is absolute; `c_1` depends on `P`. -/
theorem xiStar_sub_x_le_unifOf (D : OuterTipDatum) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xiStar → xiStar - x ≤ 4 * lam c * (sigmaHatOf D P c xiStar - sigmaHatOf D P c x) := by
  obtain ⟨ρ, hρ, hρξ, hmonoU⟩ := sigmaHat_le_iff_unifOf D
  obtain ⟨ρ2, hρ2, hρ2ξ, hgeU⟩ := tauHat_sub_ge_unifOf D
  refine ⟨min ρ ρ2, lt_min hρ hρ2, lt_of_le_of_lt (min_le_left _ _) hρξ, fun P => ?_⟩
  obtain ⟨c1m, hc1m, hmono⟩ := hmonoU P
  obtain ⟨c12, hc12, hge⟩ := hgeU P
  refine ⟨max c1m c12, le_trans hc1m (le_max_left _ _),
    fun c hc x hx1 hx2 => ?_⟩
  have hc0 : 0 < c := by linarith [le_max_right c1m c12, hc12]
  have hl0 := lam_pos7 hc0
  have hm1 : min ρ ρ2 ≤ ρ := min_le_left _ _
  have hm2 : min ρ ρ2 ≤ ρ2 := min_le_right _ _
  have hxw : x ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hxw2 : x ∈ Set.Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hsw : xiStar ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hsw2 : xiStar ∈ Set.Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hm := (hmono c ((le_max_left _ _).trans hc) _ hxw xiStar hsw).1 hx2
  have h4 := hge c ((le_max_right _ _).trans hc) xiStar hsw2 x hxw2
  have ht : tauHatOf D P c x ≤ tauHatOf D P c xiStar := by
    unfold sigmaHatOf at hm
    exact (div_le_div_iff_of_pos_right hl0).1 hm
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h4
  unfold sigmaHatOf
  have : 4 * lam c * (tauHatOf D P c xiStar / lam c - tauHatOf D P c x / lam c) = 4 * (tauHatOf D P c xiStar - tauHatOf D P c x) := by
    field_simp
  rw [this]
  linarith



/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiStar_sub_x_le_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiStar_sub_x_le_unifOf

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Uniform derivative envelope of `XiDet`.**  The radius is absolute; `C`, `c_1` depend on `P`. -/
theorem xiDet_deriv_envelope_unifOf (D : UpperDatum) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : UpperParams, ∃ C c1 : ℝ, 0 < C ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (k : ℕ) (y : ℝ), y ∈ Icc (xiStar - ρ) (xiStar + 2) →
      chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ) (xiStar + 2) →
      y ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) → 0 < epsPrimeOf D P c k → epsPrimeOf D P c k ≤ 1 / 8 →
      DifferentiableAt ℝ (XiDetOf D P c k) y ∧
        |deriv (XiDetOf D P c k) y| ≤
          C * (epsPrimeOf D P c k ^ 2 / ((y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2 + epsPrimeOf D P c k ^ 2)) := by
  obtain ⟨ρ1, M, hρ1, hρ1ξ, hM, hlipU⟩ := tauHat_lip_unifOf D.toOuterTipDatum
  obtain ⟨ρ2, hρ2, hρ2ξ, hupU⟩ := tauHat_deriv_upper_unifOf D.toOuterTipDatum
  obtain ⟨ρ3, hρ3, hρ3ξ, hgeU⟩ := tauHat_sub_ge_unifOf D.toOuterTipDatum
  have hxs := xiStar_pos
  have hpi0 := Real.pi_pos
  set ρ := min (min ρ1 ρ2) (min ρ3 (min (xiStar / 2) 1)) with hρdef
  have hρ0 : 0 < ρ := lt_min (lt_min hρ1 hρ2) (lt_min hρ3 (lt_min (by linarith) one_pos))
  have hρ1' : ρ ≤ ρ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2' : ρ ≤ ρ2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3' : ρ ≤ ρ3 := (min_le_right _ _).trans (min_le_left _ _)
  have hρh : ρ ≤ xiStar / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ1l : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, hρ0, lt_of_le_of_lt hρ1' hρ1ξ, fun P => ?_⟩
  obtain ⟨c1a, hc1a, hlip⟩ := hlipU P.toCutoffParams
  obtain ⟨B, c1b, hB, hc1b, hup⟩ := hupU P.toCutoffParams
  obtain ⟨c1c, hc1c, hge⟩ := hgeU P.toCutoffParams
  set d0 : ℝ := min (1 / 12) (1 / (8 * M)) with hd0
  have hd0p : 0 < d0 := lt_min (by norm_num) (by positivity)
  have hd01 : d0 ≤ 1 / 12 := min_le_left _ _
  have hd0M : 4 * M * d0 ≤ 1 / 2 := by
    have : d0 ≤ 1 / (8 * M) := min_le_right _ _
    calc 4 * M * d0 ≤ 4 * M * (1 / (8 * M)) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  set b0 : ℝ := π * xiStar / 2 with hb0
  have hb0p : 0 < b0 := by positivity
  set Cb : ℝ := π / 2 * 1500 * (1 / b0 ^ 3 + 1) with hCb
  have hCb0 : 0 < Cb := by positivity
  set Cn : ℝ := (3 + 192 * (4 * M)) + Cb * 3 with hCn
  set Cf : ℝ := 10 * (12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3) with hCf
  have hCf0 : 0 < Cf := by positivity
  refine ⟨Cn + Cf, max c1a (max c1b c1c), by positivity,
    le_trans hc1a (le_max_left _ _), fun c hc k y hy hχ hne he0 he8 => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcb : c1b ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcc : c1c ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc0 : 0 < c := by linarith [le_trans hc1a hca]
  set χ := chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) with hχdef
  set e := epsPrimeOf D P c k with hedef
  have hy1 : y ∈ Icc (xiStar - ρ1) (xiStar + 2) := ⟨by linarith [hy.1], hy.2⟩
  have hy2 : y ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hy.1], hy.2⟩
  have hy3 : y ∈ Icc (xiStar - ρ3) (xiStar + 2) := ⟨by linarith [hy.1], hy.2⟩
  have hχ1 : χ ∈ Icc (xiStar - ρ1) (xiStar + 2) := ⟨by linarith [hχ.1], hχ.2⟩
  have hχ2 : χ ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hχ.1], hχ.2⟩
  have hχ3 : χ ∈ Icc (xiStar - ρ3) (xiStar + 2) := ⟨by linarith [hχ.1], hχ.2⟩
  have hy0 : 0 < y := by linarith [hy.1]
  have hχ0 : 0 < χ := by linarith [hχ.1]
  set d := y - χ with hd
  have hdne : d ≠ 0 := sub_ne_zero.mpr hne
  have hdp : 0 < |d| := abs_pos.mpr hdne
  obtain ⟨hdiffy, -, hlipy⟩ := hlip c hca y hy1
  obtain ⟨hdiffχ, hT0, -⟩ := hlip c hca χ hχ1
  have hTd : HasDerivAt (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y) y := hdiffy.hasDerivAt
  have hDge : |d| / 4 ≤ |dHatOf D P c k y| := by unfold dHatOf; exact hge c hcc y hy3 χ hχ3
  have hD0 : dHatOf D P c k y ≠ 0 := by
    intro h; rw [h, abs_zero] at hDge; linarith
  have he4 : |e| ≤ 1 / 4 := by rw [abs_of_pos he0]; linarith
  have hder := xiDet_hasDerivAtOf D P c k hy0.le hχ0.le hne he4 hTd hD0
  refine ⟨hder.differentiableAt, ?_⟩
  have hX : 0 ≤ e ^ 2 / (d ^ 2 + e ^ 2) := by positivity
  have hden : 0 < d ^ 2 + e ^ 2 := by positivity
  have hdw : |d| ≤ 3 := by
    rw [hd, abs_le]; constructor <;> linarith [hy.1, hy.2, hχ.1, hχ.2]
  have hCnX : 0 ≤ Cn * (e ^ 2 / (d ^ 2 + e ^ 2)) := by positivity
  have hCfX : 0 ≤ Cf * (e ^ 2 / (d ^ 2 + e ^ 2)) := by positivity
  rcases le_or_gt |d| d0 with hnear | hfar
  · -- near
    rw [hder.deriv]
    have hsub : uIcc y χ ⊆ Icc (xiStar - ρ1) (xiStar + 2) := Set.uIcc_subset_Icc hy1 hχ1
    have hdt : ∀ t ∈ uIcc y χ, DifferentiableAt ℝ (tauHatOf D.toOuterTipDatum P.toCutoffParams c) t :=
      fun t ht => (hlip c hca t (hsub ht)).1
    have hlt : ∀ t ∈ uIcc y χ, |deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) t - deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ| ≤
        M * |y - χ| := by
      intro t ht
      refine ((hlip c hca t (hsub ht)).2.2 χ hχ1).trans ?_
      have h1 : |t - χ| ≤ |y - χ| := by
        rw [abs_sub_comm t, abs_sub_comm y]; exact Set.abs_sub_right_of_mem_uIcc ht
      exact mul_le_mul_of_nonneg_left h1 hM.le
    have hmv := mvt_lin hdt hlt
    have hTl : |deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y - deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ| ≤ M * |d| :=
      hlipy χ hχ1
    obtain ⟨hs1, hs2, -⟩ := s_bounds he0 he8
    have hnear' := env_near (d := d) (e := e) (T0 := deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ)
      (T := deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y) (Dh := dHatOf D P c k y) (M := M) he0 he8 hdne
      (hnear.trans hd01) hT0 hTl (by unfold dHatOf; rw [hd]; convert hmv using 2) hM.le
      (by nlinarith [mul_pos hM hdp]) hs1 hs2
    rw [epsTil_eqOf D P hc0 k]
    obtain ⟨-, hs2', hxx⟩ := s_bounds he0 he8
    set s0 := sin (π * e / 2) ^ 2 with hs0def
    have hs0nn : 0 ≤ s0 := sq_nonneg _
    have hs0h : s0 ≤ 1 / 2 := by linarith
    have hs03 : s0 ≤ 3 * e ^ 2 := sin_sq_le_three he0 he8
    have hbpos : b0 ≤ π * (y + χ) / 2 := by
      rw [hb0]; have : xiStar ≤ y + χ := by linarith [hy.1, hχ.1]
      have := mul_le_mul_of_nonneg_left this hpi0.le
      linarith
    have hb2 : |π / 2 * ddDetune s0 (π * (y + χ) / 2)| ≤ Cb * s0 :=
      b_term_bound hs0nn hs0h hb0p hbpos
    have hs0X : s0 ≤ 3 * (e ^ 2 / (d ^ 2 + e ^ 2)) := by
      have := sq_le_div (sq_add_le_one hnear hd01 he0 he8) hden
      linarith
    have e1 : π / 2 * (ddDetune s0 (π * d / 2) + ddDetune s0 (π * (y + χ) / 2)) -
        (-2 * (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ * e) ^ 2 * deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y /
          (dHatOf D P c k y * (dHatOf D P c k y ^ 2 + (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ * e) ^ 2))) =
        (π / 2 * ddDetune s0 (π * d / 2) - (-2 * (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ * e) ^ 2 *
          deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y /
          (dHatOf D P c k y * (dHatOf D P c k y ^ 2 + (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ * e) ^ 2)))) +
        π / 2 * ddDetune s0 (π * (y + χ) / 2) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have := add_le_add hnear' hb2
    refine this.trans ?_
    have h3 : Cb * s0 ≤ Cb * (3 * (e ^ 2 / (d ^ 2 + e ^ 2))) := mul_le_mul_of_nonneg_left hs0X hCb0.le
    calc _ ≤ (3 + 192 * (4 * M)) * (e ^ 2 / (d ^ 2 + e ^ 2)) + Cb * (3 * (e ^ 2 / (d ^ 2 + e ^ 2))) :=
          add_le_add_right h3 _ |> fun h => by linarith [h]
      _ = Cn * (e ^ 2 / (d ^ 2 + e ^ 2)) := by rw [hCn]; ring
      _ ≤ (Cn + Cf) * (e ^ 2 / (d ^ 2 + e ^ 2)) := by
          have h := add_mul Cn Cf (e ^ 2 / (d ^ 2 + e ^ 2))
          rw [h]; exact le_add_of_nonneg_right hCfX
  · -- far
    have hb := xiDet_deriv_boundOf D P c k hy0.le hχ0.le hne he4 hTd hD0
    rw [epsTil_eqOf D P hc0 k] at hb
    obtain ⟨-, hTy, hTyB⟩ := hup c hcb y hy2
    obtain ⟨-, hT0', hT0B⟩ := hup c hcb χ hχ2
    set T0 := deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ
    set T := deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y
    have hfe := far_bound he0 hd0p hfar hDge hT0' hT0B hTy hTyB hB.le hb
    have hsq : e ^ 2 ≤ 10 * (e ^ 2 / (d ^ 2 + e ^ 2)) := sq_le_ten hdw he8 hden he0
    have hCfe : 0 ≤ 12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3 := by positivity
    calc _ ≤ (12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3) * e ^ 2 := hfe
      _ ≤ (12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3) * (10 * (e ^ 2 / (d ^ 2 + e ^ 2))) :=
          mul_le_mul_of_nonneg_left hsq hCfe
      _ = Cf * (e ^ 2 / (d ^ 2 + e ^ 2)) := by rw [hCf]; ring
      _ ≤ (Cn + Cf) * (e ^ 2 / (d ^ 2 + e ^ 2)) := by
          have h := add_mul Cn Cf (e ^ 2 / (d ^ 2 + e ^ 2))
          rw [h]; exact le_add_of_nonneg_left (by positivity)



/-- **Uniform far-tail bound on the left of `ξ_*`.**  The radius is absolute; `C`, `c_1` depend on `P`, `ν`, `Ce`. -/
theorem xiDet_far_tail_left_unifOf (D : UpperDatum) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ (P : UpperParams) (hν : P.ν0 ≤ kTip / 10)
    (Ce : ℝ), ∃ C c1 : ℝ, 0 < C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c) →
      ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xiStar →
        ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDetOf D P c k x - XiDetOf D P c k xiStar| ≤
          C * ((xiStar - x) * lam c) := by
  obtain ⟨ρ, hρ, hρξ, envU⟩ := xiDet_deriv_envelope_unifOf D
  refine ⟨ρ, hρ, hρξ, fun P hν Ce => ?_⟩
  obtain ⟨Ce', c1e, hCe', hc1e, henv⟩ := envU P
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsite⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  have hxs := xiStar_pos
  set K1 : ℝ := 16 * Ce' * E * (3 * Lc / 4) ^ 2 / 9 with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨4 * K1 + 1, max c1e c1s, by positivity, le_trans hc1e (le_max_left _ _),
    fun c hc H1 H2 H3 x hx0 hx1 => ?_⟩
  have hce : c1e ≤ c := (le_max_left _ _).trans hc
  have hcs : c1s ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [le_trans hc1e hce]
  obtain ⟨hlam1, hs⟩ := hsite c hcs H1 H2 H3
  have hl0 : 0 < lam c := lam_pos7 hc0
  have hxxs : 0 ≤ xiStar - x := by linarith
  have hper : ∀ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
      |XiDetOf D P c k x - XiDetOf D P c k xiStar| ≤ (xiStar - x) * (K1 * lam c * (k : ℝ) ^ (-(4 / 3) : ℝ)) := by
    intro k hk
    obtain ⟨hk2, hk2N⟩ := Finset.mem_Icc.1 hk
    have hkp : 0 < (k : ℝ) := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
                                 linarith
    obtain ⟨hχk, hgapk, hε0, hε8, hεE, -⟩ := hs k hk2 hk2N
    obtain ⟨q, hq, hq3, hq1, hq2, hq4⟩ := rpow_cube_data hkp
    rw [hq2] at hgapk
    have hm : ∀ y ∈ Icc x xiStar, 3 * lam c * q ^ 2 / (4 * (3 * Lc / 4)) ≤
        |y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| := by
      intro y hy
      have e1 : 3 * lam c * q ^ 2 / (4 * (3 * Lc / 4)) = lam c * q ^ 2 / Lc := by field_simp
      rw [e1]
      refine hgapk.trans ?_
      rw [abs_sub_comm, le_abs]; left; linarith [hy.2]
    have hmpos : 0 < 3 * lam c * q ^ 2 / (4 * (3 * Lc / 4)) := by positivity
    have hchi : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ) (xiStar + 2) :=
      ⟨by linarith [hχk.1], by linarith [hχk.2]⟩
    have hpt : ∀ y ∈ Icc x xiStar, DifferentiableAt ℝ (XiDetOf D P c k) y ∧
        |deriv (XiDetOf D P c k) y| ≤ Ce' * (epsPrimeOf D P c k ^ 2 / (3 * lam c * q ^ 2 / (4 * (3 * Lc / 4))) ^ 2) := by
      intro y hy
      have hyw : y ∈ Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hym := hm y hy
      have hyne : y ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) := by
        intro h; rw [h, sub_self, abs_zero] at hym; linarith
      obtain ⟨hd, hb⟩ := henv c hce k y hyw hchi hyne hε0 hε8
      refine ⟨hd, hb.trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ hCe'.le
      have hme : (3 * lam c * q ^ 2 / (4 * (3 * Lc / 4))) ^ 2 ≤ (y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2 := by
        rw [← sq_abs (y - _)]; gcongr
      calc epsPrimeOf D P c k ^ 2 / ((y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2 + epsPrimeOf D P c k ^ 2)
          ≤ epsPrimeOf D P c k ^ 2 / (y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2 := by
            apply div_le_div_of_nonneg_left (sq_nonneg _) (lt_of_lt_of_le (by positivity) hme) (by linarith [sq_nonneg (epsPrimeOf D P c k)])
        _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hme
    have hmv := mvt_of_deriv_le hx1 (fun y hy => (hpt y hy).1) (fun y hy => (hpt y hy).2)
    have hmv' := (abs_sub_comm (XiDetOf D P c k x) (XiDetOf D P c k xiStar)).le.trans hmv
    refine hmv'.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hxxs
    rw [hq4]
    have := far_arith hCe'.le hE (by positivity : 0 < 3 * Lc / 4) hl0 hq hεE
    calc _ ≤ _ := this
      _ = _ := by rw [hK1]; ring
  have htail := tail_rpow43 1 (2 * Nsplit P.toCutoffParams c)
  have hIcc : Finset.Icc 2 (2 * Nsplit P.toCutoffParams c) = Finset.Icc (1 + 1) (2 * Nsplit P.toCutoffParams c) := rfl
  have h2 : (2 : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  calc _ ≤ ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
        (xiStar - x) * (K1 * lam c * (k : ℝ) ^ (-(4 / 3) : ℝ)) := Finset.sum_le_sum hper
    _ = (xiStar - x) * (K1 * lam c) * ∑ k ∈ Finset.Icc (1 + 1) (2 * Nsplit P.toCutoffParams c),
        (k : ℝ) ^ (-(4 / 3) : ℝ) := by
        rw [hIcc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (xiStar - x) * (K1 * lam c) * (4 * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine htail.trans ?_
        norm_num
        exact h2
    _ = (4 * K1) * ((xiStar - x) * lam c) := by ring
    _ ≤ (4 * K1 + 1) * ((xiStar - x) * lam c) := by
        have : 0 ≤ (xiStar - x) * lam c := by positivity
        nlinarith



/-- **Uniform lobe bound for `XiDet` differences.**  The radius is absolute; `A`, `c_1` depend on `P`, `ν`, `Ce`. -/
theorem xiDet_diff_lobe_unifOf (D : UpperDatum) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce : ℝ),
    ∃ A c1 : ℝ, 0 ≤ A ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xiStar →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k x -
            ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k xiStar| ≤
          A * lam c ^ 2 * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) := by
  obtain ⟨ρl, hρl, hρlξ, farU⟩ := xiDet_far_tail_left_unifOf D
  obtain ⟨ρx, hρx, hρxξ, xsU⟩ := xiStar_sub_x_le_unifOf D.toOuterTipDatum
  refine ⟨min ρl ρx, lt_min hρl hρx, lt_of_le_of_lt (min_le_left _ _) hρlξ, fun P hν Ce => ?_⟩
  have hκ := kappaComb_pos
  obtain ⟨Cl, c1l, hCl, hc1l, hleft⟩ := farU P hν Ce
  obtain ⟨c1x, hc1x, hxs⟩ := xsU P.toCutoffParams
  obtain ⟨c1a, hc1a, ha⟩ := airyArg_xiStar_leOf D.toOuterTipDatum P.toCutoffParams
  refine ⟨4 * Cl * (1 / kappaComb + 1), max (max c1l c1x) c1a, by positivity,
    le_trans hc1l ((le_max_left _ _).trans (le_max_left _ _)), fun c hc hH x hx1 hx2 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcl, hcx⟩, hca⟩ := hc
  have hc0 : 0 < c := by linarith [le_trans hc1l hcl]
  have hl0 := lam_pos7 hc0
  have hm1 : min ρl ρx ≤ ρl := min_le_left _ _
  have hm2 : min ρl ρx ≤ ρx := min_le_right _ _
  have h1 := hleft c hcl hH.1 hH.2.1 hH.2.2 x (by linarith) hx2
  have h2 := hxs c hcx x (by linarith) hx2
  have h3 : -(1 / kappaComb) ≤ sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar := by
    have h2 : -(1 : ℝ) ≤ kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar := (abs_le.1 (ha c hca)).1
    have h3 : -(1 / kappaComb) = (-1) / kappaComb := by ring
    rw [h3, div_le_iff₀ hκ]; linarith
  have h4 : sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar ≤ 1 / kappaComb := by
    have h2 : kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar ≤ 1 := (abs_le.1 (ha c hca)).2
    rw [le_div_iff₀ hκ]; linarith
  have habs := le_abs_self (-(sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x))
  have habs0 := abs_nonneg (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)
  rw [abs_neg] at habs
  have h5 : sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x ≤
      (1 / kappaComb + 1) * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) := by
    have : 0 < 1 / kappaComb := by positivity
    nlinarith only [h4, habs, habs0, this]
  have hx0 : 0 ≤ xiStar - x := by linarith
  have h6 : (xiStar - x) * lam c ≤ 4 * lam c ^ 2 * ((1 / kappaComb + 1) * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|)) := by
    have e1 := mul_le_mul_of_nonneg_right h2 hl0.le
    have e2 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 4 * lam c ^ 2)
    have e3 : 4 * lam c * (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) * lam c =
        4 * lam c ^ 2 * (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) := by ring
    linarith only [e1, e2, e3]
  have hsum : |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k x -
        ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k xiStar| ≤
      ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDetOf D P c k x - XiDetOf D P c k xiStar| := by
    rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
  refine hsum.trans (h1.trans ?_)
  calc Cl * ((xiStar - x) * lam c) ≤ Cl * (4 * lam c ^ 2 * ((1 / kappaComb + 1) * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|))) :=
        mul_le_mul_of_nonneg_left h6 hCl.le
    _ = _ := by ring



/-- **Uniform below-window sum of `XiDet`.**  The radius is absolute (from `xiDet_site_le_unif`); `C`, `c_1` depend on `P`, `ν`, `Ce`. -/
theorem xiDet_sum_below_unifOf (D : UpperDatum) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce : ℝ),
    ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c) →
      ∀ x : ℝ, x ∈ Set.Icc (xiStar - ρ) (xiStar + 1) → x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (3 / 2 : ℝ) →
        ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDetOf D P c k x| ≤ C / c := by
  obtain ⟨ρ, Cs, hρ, hρξ, hCs, siteU⟩ := xiDet_site_le_unifOf D
  refine ⟨ρ, hρ, hρξ, fun P hν Ce => ?_⟩
  obtain ⟨c1s, hc1s, hsite⟩ := siteU P
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gapOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  have hν0 := P.ν0_pos
  set K : ℝ := 4 * Lg with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨Ca, hCa, hsum⟩ := xiStar_sum_arith (ν := 2 * P.ν0)
    (a := Cs * E + Cs * B ^ 2 * E ^ 2 * K ^ 2) (b := Cs * B ^ 2 * E * K) (by positivity) (by positivity) (by positivity)
  refine ⟨Ca, max (max c1s c1l) (max c1sd (2 / P.ν0)), hCa,
    le_trans hc1s ((le_max_left _ _).trans (le_max_left _ _)), fun c hc hE1 hCe hlow x hx hxle => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcs, hcl⟩, hcsd, hcν⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1s hcs
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  obtain ⟨hl1, hdata⟩ := hsd c hcsd hE1 hCe hlow
  set Ns := Nsplit P.toCutoffParams c with hNs
  have hNge := nsplit_ge P.toCutoffParams hcν
  have hNs1 : 1 ≤ Ns := by exact_mod_cast hNge.1
  have hNle : (Ns : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hidx : 2 * Ns - 1 + 1 = 2 * Ns := by omega
  rw [← hidx]
  refine hsum hc1 (N := 2 * Ns - 1) ?_ _ (fun k hk2 hk1 => ?_)
  · have : ((2 * Ns - 1 : ℕ) : ℝ) ≤ 2 * Ns := by
      have : 2 * Ns - 1 ≤ 2 * Ns := Nat.sub_le _ _
      exact_mod_cast this
    linarith
  have hk2N : k ≤ 2 * Ns := by omega
  obtain ⟨hy, -, he0, he8, he2, het⟩ := hdata k hk2 hk2N
  set y := chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) with hydef
  have hkpos : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hu : 1 ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hkN : (k : ℝ) ≤ 2 * Ns := by exact_mod_cast hk2N
  -- the gap
  have hg := hgap c hcl (3 / 2 : ℝ) (k : ℝ) (by norm_num) (by linarith) hkN
  have hq3 : 0 < (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hcube : (k : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) = k := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hdlow : lam c * (k : ℝ) ^ (2 / 3 : ℝ) / K ≤ y - x := by
    rw [div_le_iff₀ hK0]
    have h1 : y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (3 / 2 : ℝ) ≤ y - x := by linarith
    have h2 : lam c * ((k : ℝ) - 3 / 2) ≤ Lg * (k : ℝ) ^ (1 / 3 : ℝ) * (y - x) := by
      refine hg.trans ?_
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    -- λ k^{2/3} (4 Lg) ... : multiply by k^{2/3}
    have h3 : lam c * ((k : ℝ) / 4) ≤ Lg * (k : ℝ) ^ (1 / 3 : ℝ) * (y - x) := by
      refine le_trans (mul_le_mul_of_nonneg_left (by linarith) hl0.le) h2
    have h4 : lam c * (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) ≤ (y - x) * (K * (k : ℝ) ^ (1 / 3 : ℝ)) := by
      have e1 : lam c * (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) = lam c * k := by
        rw [mul_assoc, mul_comm ((k : ℝ) ^ (2 / 3 : ℝ)), hcube]
      rw [e1, hK]
      nlinarith only [h3]
    exact le_of_mul_le_mul_right (by linarith [h4, mul_comm (y - x) (K * (k : ℝ) ^ (1 / 3 : ℝ))] : lam c * (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) ≤ (y - x) * K * (k : ℝ) ^ (1 / 3 : ℝ)) hq3
  have hd0 : 0 < y - x := lt_of_lt_of_le (by positivity) hdlow
  have hxne : x ≠ y := by intro h; linarith
  have hab : |x - y| = y - x := by rw [abs_sub_comm]; exact abs_of_pos hd0
  have hT := hsite c hcs (k := k) (x := x) ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hxne he0 he8
  rw [hab] at hT
  have hsq : (x - y) ^ 2 = (y - x) ^ 2 := by ring
  rw [hsq] at hT
  have hexp : Real.exp (-π * (y - x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith only [Real.pi_pos, hd0]
  have hT' : |XiDetOf D P c k x| ≤ Cs * epsPrimeOf D P c k ^ 2 + Cs * ((y - x) + epsPrimeOf D P c k ^ 2) *
      (epsTilOf D P c k ^ 2 / (y - x) ^ 2) := by
    refine hT.trans ?_
    have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ Cs * epsPrimeOf D P c k ^ 2)
    nlinarith only [this]
  have := site_arith (C := Cs) (E := E) (B := B) (K := K) (l := lam c) (u := (k : ℝ) ^ (2 / 3 : ℝ))
    (d := y - x) (e := epsPrimeOf D P c k) (et := epsTilOf D P c k) hCs.le hE hB hK0 hl0 hl1 hu hdlow he2 het hT'
  rw [Real.rpow_neg (by positivity)]
  exact this



/-- **Uniform window sum of `XiDet`.**  The radius is absolute; `Km`, `νs`, `C`, `c_1` as in `xiDet_sum_window`. -/
theorem xiDet_sum_window_unifOf (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧
    ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c → ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k x| ≤
          C * (lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) := by
  obtain ⟨νs, hνs, hνs10, Km, htot⟩ := xiDet_cell_totalOf D
  obtain ⟨ρb, hρb, hρbξ, sbU⟩ := xiDet_sum_below_unifOf D
  obtain ⟨ρs, hρs, hρsξ, sigU⟩ := sigmaHat_le_iff_unifOf D.toOuterTipDatum
  refine ⟨νs, hνs, hνs10, Km, ρb, hρb, hρbξ, fun P hP hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  obtain ⟨Ct, c1t, hCt, hc1t, ht⟩ := htot P hP hK hCI Ce
  obtain ⟨Cb, c1b, hCb, hc1b, hb⟩ := sbU P hν Ce
  obtain ⟨Cσ, c1σ, hCσ, hc1σ, hσ⟩ := sigmaHat_cell_leOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨c1s, hc1s, hsig⟩ := sigU P.toCutoffParams
  obtain ⟨c1R, hc1R, hSr⟩ := UpperE1.S_rangeOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivsOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gapOf D.toOuterTipDatum P.toCutoffParams hν
  have hp0 : 0 ≤ (1 + Cσ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  refine ⟨Cb + Ct * (1 + Cσ) ^ (1 / 2 : ℝ) + Ct,
    max (max (max c1t c1b) (max c1σ c1s)) (max (max c1R c1T) (max c1l (4 / P.ν0))), by positivity, ?_, ?_⟩
  · have := le_max_left c1t c1b
    have := le_max_left (max c1t c1b) (max c1σ c1s)
    have := le_max_left (max (max c1t c1b) (max c1σ c1s)) (max (max c1R c1T) (max c1l (4 / P.ν0)))
    linarith
  intro c hc hH x hxlo hxhi hxs
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hct, hcb⟩, hcσ, hcs⟩, ⟨hcR, hcT⟩, hcl, hcν⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1t hct
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  obtain ⟨hE1, hCe, hlow⟩ := hH
  set N := Nsplit P.toCutoffParams c with hN
  have hcN : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hN4 : (2 : ℝ) ≤ N := by
    have : 4 ≤ P.ν0 * c := by rwa [div_le_iff₀ hν0, mul_comm] at hcν
    linarith [hNge.2]
  have hN2 : 2 ≤ N := by exact_mod_cast hN4
  have hNle : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hr0 : 0 ≤ c⁻¹ := by positivity
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hKc : 0 < Kw / c := by positivity
  have hchi : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * N →
      xiStar < chiTildeOf D.toOuterTipDatum P.toCutoffParams c a ∧ chiTildeOf D.toOuterTipDatum P.toCutoffParams c a ≤ xiStar + 1 ∧
        tauHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c a) = SfunOf D.toOuterTipDatum P.toCutoffParams c a := fun a h1 h2 => by
    obtain ⟨h, h', h'', -⟩ := hk' a h1 h2
    exact ⟨by linarith, h', h''⟩
  by_cases hlob : x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (3 / 2 : ℝ)
  · have h3 := hchi (3 / 2 : ℝ) (by norm_num) (by linarith)
    have hbb0 := hb c hcb hE1 hCe hlow x ⟨hxlo, by linarith [h3.2.1]⟩ hlob
    have hbb : |∑ k ∈ Icc 2 (2 * N), XiDetOf D P c k x| ≤ Cb / c := (abs_sum_le_sum_abs _ _).trans hbb0
    have e : Cb / c = Cb * c⁻¹ := div_eq_mul_inv _ _
    rw [e] at hbb
    have hq : 0 ≤ lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) := by positivity
    have hfin : Cb * c⁻¹ ≤ (Cb + Ct * (1 + Cσ) ^ (1 / 2 : ℝ) + Ct) * (lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) := by
      nlinarith only [mul_nonneg hCb hq, mul_nonneg (mul_nonneg hCt hp0) hq, mul_nonneg hCt hq,
        mul_nonneg (mul_nonneg hCt hp0) hr0, mul_nonneg hCt hr0, hCb, hr0, hq, hbb]
    linarith [hbb, hfin]
  · push Not at hlob
    -- x ≤ χ̃(N + 1/2)
    have hxN : x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((N : ℝ) + 1 / 2) := by
      have hg := hgap c hcl (N : ℝ) ((N : ℝ) + 1 / 2) (by linarith) (by linarith) (by linarith)
      have hβ : 0 < Lg * ((N : ℝ) + 1 / 2) ^ (1 / 3 : ℝ) := mul_pos hLg (Real.rpow_pos_of_pos (by linarith) _)
      have hpos : 0 < lam c * (((N : ℝ) + 1 / 2) - N) := mul_pos hl0 (by linarith)
      have : 0 < chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((N : ℝ) + 1 / 2) - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (N : ℝ) := by
        by_contra hneg
        push Not at hneg
        nlinarith only [hg, hpos, hβ, mul_nonneg hβ.le (neg_nonneg.2 hneg)]
      have hx' : x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (N : ℝ) := hxhi
      linarith
    obtain ⟨n, hn2, hnN, hL, hR⟩ := cell_index (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) N hN2 x hlob.le hxN
    have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hT := ht c hct ⟨hE1, hCe, hlow⟩ n x hn2 hnN (hxs n hn2 (by omega)) hL hR
    have hs := hσ c hcσ n hn2 (by linarith) x hL hR
    -- σ̂ x ≥ 0
    have hy1 := hchi ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
    have hSpos : 0 < SfunOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) := by
      have hac : (n : ℝ) - 1 / 2 ≤ kTip / 4 * c := by
        have := mul_le_mul_of_nonneg_right hν hc0.le
        nlinarith only [hnr, hNle, this, hc0, hk]
      have := (hSr c hcR ((n : ℝ) - 1 / 2) (by linarith) hac).1
      linarith
    have hsg : 0 ≤ sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x := by
      have h := (hsig c hcs (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2))
        ⟨by linarith [hy1.1, hρs], by linarith [hy1.2.1]⟩ x ⟨by linarith [hy1.1, hρs, hL], by linarith [hy1.1, hL, hR, (hchi ((n : ℝ) + 1 / 2) (by linarith) (by linarith)).2.1]⟩).1 hL
      have e : sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2)) =
          SfunOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) / lam c := by
        unfold sigmaHatOf; rw [hy1.2.2]
      rw [e] at h
      exact le_trans (div_nonneg hSpos.le hl0.le) h
    have hpc := pow_conv (n := n) (s := sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) (Cσ := Cσ) (by linarith) hCσ hsg hs
    rw [abs_of_nonneg hsg]
    set q := (1 + sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ^ (-(1 / 2) : ℝ) with hq
    have hq0 : 0 ≤ q := Real.rpow_nonneg (by linarith) _
    have h1 : lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ (1 + Cσ) ^ (1 / 2 : ℝ) * (lam c * q) := by
      have := mul_le_mul_of_nonneg_left hpc hl0.le
      nlinarith only [this]
    have hlq : 0 ≤ lam c * q := by positivity
    calc _ ≤ Ct * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := hT
      _ ≤ Ct * ((1 + Cσ) ^ (1 / 2 : ℝ) * (lam c * q) + c⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hCt
      _ ≤ _ := by
        nlinarith only [mul_nonneg hCb hlq, mul_nonneg hCb hr0, mul_nonneg (mul_nonneg hCt hp0) hlq,
          mul_nonneg hCt hlq, mul_nonneg hCt hr0, mul_nonneg (mul_nonneg hCt hp0) hr0]



/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_deriv_envelope_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_deriv_envelope_unifOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_far_tail_left_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_far_tail_left_unifOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_diff_lobe_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_diff_lobe_unifOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_sum_below_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_sum_below_unifOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_sum_window_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_sum_window_unifOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
