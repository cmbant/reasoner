module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidUps
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidTerms

/-!
# FIVE-U package E1: the middle-band heights `n_0 < k ≤ N_split` (Lemma C11 (1), `cts:design`)

`e1MiddleBand : E1MiddleBand`.  For `2 ≤ k ≤ N_split` and `x = χ̃_k`, `cosh(2π η_k) - 1 = Υ_k (R Θ - q_sub + C_I R Θ S_1 + C_I S_2)`
with `Θ = 1 - e^{-A}`; `|q_sub| ≤ Q g² e^{-A} R ≤ R Θ` (`mid_facts`, `qTheta`), `0 < Υ_k ≤ Υ_M` (`upsilon_bounds`),
`C_I Θ S_1 ≤ 1` and `C_I S_2 ≤ λ k^{2/3}` for large `c` (`S1_le`, `S2_le`), and `R ≤ 7 C_y (x - ξ_*) ≤ 14 C_y C_s' λ k^{2/3}`.
Hence `0 < cosh(2πη_k) - 1 ≤ C λ k^{2/3} ≤ 1` for `ν_0` small.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

lemma coshm1Of_mid_eq (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ)
    (h1 : ¬ k ≤ P.n0) (h2 : k ≤ Nsplit P.toCutoffParams c) :
    coshm1Of D P c k = Upsilon c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) k *
      (Rdel (delta P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
            (aOfX (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) * |airyZero k|))) -
        qSubOf D P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) +
        P.CI * Rdel (delta P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
            (aOfX (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) * |airyZero k|))) *
          ((k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
            lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c) +
        P.CI * (c ^ (-(2 / 3) : ℝ) *
            tauReg P.toCutoffParams c (aOfX (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) *
            (k : ℝ) ^ (-(2 / 3) : ℝ) +
          c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) + c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) +
          c ^ (-2 : ℝ) * (k : ℝ))) := by
  unfold coshm1Of
  simp only [h1, h2, ↓reduceIte]

lemma coshm1_mid_eq (P : UpperParams) (c : ℝ) (k : ℕ) (h1 : ¬ k ≤ P.n0) (h2 : k ≤ Nsplit P.toCutoffParams c) :
    coshm1 P c k = Upsilon c (chiTilde P.toCutoffParams c (k : ℝ)) k *
      (Rdel (delta P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
            (aOfX (chiTilde P.toCutoffParams c (k : ℝ))) * |airyZero k|))) -
        qSub P.toCutoffParams c (chiTilde P.toCutoffParams c (k : ℝ)) +
        P.CI * Rdel (delta P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
            (aOfX (chiTilde P.toCutoffParams c (k : ℝ))) * |airyZero k|))) *
          ((k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
            lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c) +
        P.CI * (c ^ (-(2 / 3) : ℝ) *
            tauReg P.toCutoffParams c (aOfX (chiTilde P.toCutoffParams c (k : ℝ))) *
            (k : ℝ) ^ (-(2 / 3) : ℝ) +
          c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) + c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) +
          c ^ (-2 : ℝ) * (k : ℝ))) := by
  unfold coshm1
  simp only [h1, h2, ↓reduceIte]

lemma small_zc (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → M * c ^ (-(1 / 3) : ℝ) ≤ ε := by
  obtain ⟨c0, hc0, h⟩ := exists_rpow_neg_le (p := 1 / 3) (ε := ε / (|M| + 1)) (by norm_num) (by positivity)
  refine ⟨c0, hc0, fun c hc => ?_⟩
  have h1 := h c hc
  have h2 : 0 ≤ c ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [le_div_iff₀ (by positivity)] at h1
  have h3 : M * c ^ (-(1 / 3) : ℝ) ≤ |M| * c ^ (-(1 / 3) : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self M) h2
  nlinarith only [h1, h3, h2, abs_nonneg M]


/-- **The middle-band heights** (`E1Of D`, twelfth and thirteenth conjuncts for `n_0 < k ≤ N_split`)
over `D : UpperDatum`.  Class: proved. -/
theorem e1MiddleBandOf (D : UpperDatum) : E1MiddleBandOf D := by
  obtain ⟨Q, B3, B4, rW, hQ, hB3, hB4, hrW, hrW1, Cσ, hCσ, hfacts⟩ := mid_factsOf D
  obtain ⟨ΥM, hΥM, hups⟩ := upsilon_boundsOf D.toOuterTipDatum
  obtain ⟨cs, Cs', hcs, hCs', hsite⟩ := airySite_two_sided
  have hkt := kTip_pos
  have hpi := Real.pi_pos
  have hC1 : 0 < C1c := Real.cosh_pos _
  have hS1 : 0 < S1c + 1 := by
    have : 0 < S1c := Real.sinh_pos_iff.mpr (by have := xiStar_pos; positivity)
    linarith
  set Cy : ℝ := C1c * π * (S1c + 1) / 8 with hCy
  have hCy0 : 0 < Cy := by positivity
  have hkp : 0 < kTip ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hkt _
  have hkn : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hkt _
  have hkpn : kTip ^ (2 / 3 : ℝ) * kTip ^ (-(2 / 3) : ℝ) = 1 := by
    rw [← Real.rpow_add hkt]; norm_num
  set ustar : ℝ := min (min (rW / 8) (1 / (2 * Q * kTip ^ (2 / 3 : ℝ) + 1))) (1 / (ΥM * (84 * Cy + 1))) with hustar
  have hus0 : 0 < ustar := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hus1 : ustar ≤ rW / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hus2 : ustar ≤ 1 / (2 * Q * kTip ^ (2 / 3 : ℝ) + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hus3 : ustar ≤ 1 / (ΥM * (84 * Cy + 1)) := min_le_right _ _
  refine ⟨min (kTip / 10) (kTip * ustar ^ (3 / 2 : ℝ)), lt_min (by positivity) (by positivity),
    fun _ => 0, 0, 0, fun P0 hP0 _ => ?_⟩
  refine ⟨1 + ΥM * (42 * Cy * Cs' + 1), by nlinarith [mul_pos hΥM (by positivity : 0 < 42 * Cy * Cs' + 1)],
    fun P hP _ _ => ?_⟩
  subst hP
  have hν : P.ν0 ≤ kTip / 10 := hP0.trans (min_le_left _ _)
  have hu : (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ ustar := by
    have h1 : P.ν0 / kTip ≤ ustar ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hkt]; have := hP0.trans (min_le_right _ _); linarith
    calc (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ (ustar ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by have := P.ν0_pos; positivity) h1 (by norm_num)
      _ = ustar := by rw [← Real.rpow_mul hus0.le]; norm_num
  have hsm : 4 * (P.ν0 / kTip) ^ (2 / 3 : ℝ) < rW := by linarith only [hu, hus1, hrW]
  have hK := P.Kδ_pos
  have hCI := P.one_le_CI
  obtain ⟨c1a, hc1a, hf⟩ := hfacts P.toCutoffParams hν hsm
  obtain ⟨c1u, hc1u, hup⟩ := hups P.toCutoffParams hν
  obtain ⟨c1m, hc1m, hm⟩ := mid_pointOf D.toOuterTipDatum P.toCutoffParams hν
  -- thresholds
  set M1 : ℝ := 3 * B4 * P.Kδ + 1 + kTip ^ (-(2 / 3) : ℝ) + 3 with hM1
  have hM10 : 0 < M1 := by positivity
  set M2 : ℝ := 3 * Cσ * P.Kδ + 3 with hM2
  have hM20 : 0 < M2 := by positivity
  set ε : ℝ := min (min (1 / (P.CI * M1)) (kTip ^ (-(2 / 3) : ℝ) / (P.CI * M2))) 1 with hε
  have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) one_pos
  obtain ⟨c1e, hc1e, he⟩ := small_zc 1 hε0
  refine ⟨max (max (max (max c1a c1u) c1m) (max c1e ((8 * P.Kδ) ^ 2 + 1)))
    (Real.exp (2 * Q / (B3 * P.Kδ)) + 1), fun c hc k hk hkN => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hca, hcu⟩, hcm⟩, hce, hc8⟩, hcL⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (8 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hk2 : 2 ≤ k := by have := P.two_le_n0; omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨⟨hxi, hxW⟩, ⟨hτ0, hτu⟩, hq, hAlo, hAhi⟩ := hf c hca k hk2 hkN
  obtain ⟨hΥ0, hΥM'⟩ := hup c hcu k hk2 hkN
  obtain ⟨-, htau, hx2, hx3, hlams, -⟩ := hm c hcm k hk2 hkN
  have hr1 : chiTildeOf D.toOuterTipDatum P.toCutoffParams c k - xiStar ≤ 1 := by linarith only [hxW, hrW1]
  set x := chiTildeOf D.toOuterTipDatum P.toCutoffParams c k with hxdef
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδ4 := delta_le_quarter P.toCutoffParams hc8
  obtain ⟨hR0, -, hR7⟩ := Rdel_facts hxi hδ0 hδ4
  set R := Rdel (delta P.toCutoffParams c) x with hRdef
  set A : ℝ := 2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c (aOfX x) * |airyZero k| with hA
  have hA0 : 0 ≤ A := by positivity
  set zc : ℝ := c ^ (-(1 / 3) : ℝ) with hzc
  set zk : ℝ := (k : ℝ) ^ (1 / 3 : ℝ) with hzk
  have hzc0 : 0 < zc := Real.rpow_pos_of_pos hc0 _
  have hzk0 : 0 < zk := Real.rpow_pos_of_pos hk0 _
  have hzc1 : zc ≤ 1 := by have := he c hce; linarith only [this, hε, min_le_right (min (1 / (P.CI * M1)) (kTip ^ (-(2 / 3) : ℝ) / (P.CI * M2))) 1]
  have hzcε1 : zc ≤ 1 / (P.CI * M1) := by
    have := he c hce
    have h2 : ε ≤ 1 / (P.CI * M1) := (min_le_left _ _).trans (min_le_left _ _)
    linarith only [this, h2]
  have hzcε2 : zc ≤ kTip ^ (-(2 / 3) : ℝ) / (P.CI * M2) := by
    have := he c hce
    have h2 : ε ≤ kTip ^ (-(2 / 3) : ℝ) / (P.CI * M2) := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [this, h2]
  have hzc2 : c ^ (-(2 / 3) : ℝ) = zc ^ 2 := rpow_eq_pow hc0.le _ 2 _ (by norm_num)
  have hg2 : (zc * zk) ^ 2 = c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) := by
    rw [mul_pow, ← hzc2, ← rpow_eq_pow hk0.le (1 / 3 : ℝ) 2 (2 / 3) (by norm_num)]
  have hlam : lam c = kTip ^ (-(2 / 3) : ℝ) * zc ^ 2 := by rw [lam_eq hc0, hzc2]
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  -- λ k^{2/3} and g²
  have hZu : lam c * (k : ℝ) ^ (2 / 3 : ℝ) ≤ ustar := (lam_mul_rpow_le P.toCutoffParams hc0 hkN).trans hu
  have hZeq : lam c * (k : ℝ) ^ (2 / 3 : ℝ) = kTip ^ (-(2 / 3) : ℝ) * (zc * zk) ^ 2 := by
    rw [hg2, hlam, hzc2]
    have : (k : ℝ) ^ (2 / 3 : ℝ) = zk ^ 2 := rpow_eq_pow hk0.le (1 / 3 : ℝ) 2 _ (by norm_num)
    rw [this]; ring
  have hgu : (zc * zk) ^ 2 ≤ kTip ^ (2 / 3 : ℝ) * ustar := by
    have h1 : kTip ^ (-(2 / 3) : ℝ) * (zc * zk) ^ 2 ≤ ustar := hZeq ▸ hZu
    have h2 : (zc * zk) ^ 2 = kTip ^ (2 / 3 : ℝ) * (kTip ^ (-(2 / 3) : ℝ) * (zc * zk) ^ 2) := by
      rw [← mul_assoc, hkpn, one_mul]
    rw [h2]; exact mul_le_mul_of_nonneg_left h1 hkp.le
  -- q_sub ≤ R Θ
  set Θ : ℝ := 1 - Real.exp (-A) with hΘ
  have hex0 : 0 < Real.exp (-A) := Real.exp_pos _
  have hΘ0 : 0 ≤ Θ := by
    have : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hΘ1 : Θ ≤ 1 := by linarith
  have hΘA : Θ ≤ A := by have := Real.add_one_le_exp (-A); linarith
  have hlogL : 2 * Q ≤ B3 * (P.Kδ * Real.log c) := by
    have h1 : 2 * Q / (B3 * P.Kδ) ≤ Real.log c := by
      have : Real.exp (2 * Q / (B3 * P.Kδ)) ≤ c := by linarith only [hcL]
      calc 2 * Q / (B3 * P.Kδ) = Real.log (Real.exp (2 * Q / (B3 * P.Kδ))) := (Real.log_exp _).symm
        _ ≤ Real.log c := Real.log_le_log (Real.exp_pos _) this
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith only [h1]
  have hQg : Q * (zc * zk) ^ 2 ≤ 1 / 2 := by
    have h1 : Q * (zc * zk) ^ 2 ≤ Q * (kTip ^ (2 / 3 : ℝ) * ustar) := mul_le_mul_of_nonneg_left hgu hQ.le
    have h2 : Q * (kTip ^ (2 / 3 : ℝ) * ustar) ≤ 1 / 2 := by
      have h3 : ustar * (2 * Q * kTip ^ (2 / 3 : ℝ) + 1) ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hus2; exact hus2
      nlinarith only [h3, hus0, mul_pos hQ hkp]
    linarith only [h1, h2]
  have hqT : Q * (zc * zk) ^ 2 * Real.exp (-A) ≤ Θ :=
    qTheta hQ.le (by positivity) hQg hAlo hlogL hA0
  have hq' : |qSubOf D P.toCutoffParams c x| ≤ R * Θ := by
    refine hq.trans ?_
    calc Q * (zc * zk) ^ 2 * Real.exp (-A) * R ≤ Θ * R := mul_le_mul_of_nonneg_right hqT hR0.le
      _ = R * Θ := by ring
  -- log c ≤ 3 c^{1/3}
  have hlog3 : Real.log c ≤ 3 * c ^ (1 / 3 : ℝ) := by
    have := Real.log_le_rpow_div hc0.le (by norm_num : (0 : ℝ) < 1 / 3)
    have e : c ^ (1 / 3 : ℝ) / (1 / 3) = 3 * c ^ (1 / 3 : ℝ) := by ring
    linarith only [this, e]
  have hc13 : c ^ (1 / 3 : ℝ) * zc = 1 := by
    rw [hzc, ← Real.rpow_add hc0]; norm_num
  have hlogz : Real.log c * zc ^ 2 ≤ 3 * zc := by
    have h1 := mul_le_mul_of_nonneg_right hlog3 (sq_nonneg zc)
    have : 3 * c ^ (1 / 3 : ℝ) * zc ^ 2 = 3 * zc * (c ^ (1 / 3 : ℝ) * zc) := by ring
    rw [hc13] at this; linarith only [h1, this]
  have hlogc3 : c ^ (-1 : ℝ) * Real.log c ≤ 3 * zc := by
    have e1 : c ^ (-1 : ℝ) = zc ^ 3 := rpow_eq_pow hc0.le _ 3 _ (by norm_num)
    have h0 : 0 ≤ Real.log c := Real.log_nonneg hc1'.le
    rw [e1]
    have h1 : zc ^ 3 * Real.log c = zc * (Real.log c * zc ^ 2) := by ring
    have h2 : zc * (Real.log c * zc ^ 2) ≤ zc * (3 * zc) := mul_le_mul_of_nonneg_left hlogz hzc0.le
    nlinarith only [h1, h2, hzc1, hzc0]
  -- C_I Θ S_1 ≤ 1
  have hS1 : P.CI * Θ * ((k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
      lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c) ≤ 1 := by
    have h1 := S1_le (c := c) (k := (k : ℝ)) (Θ := Θ) (A := A) (B := B4 * (P.Kδ * Real.log c)) (Λ := lam c)
      hc1' hk1 hΘ0 hΘ1 hΘA hAhi (mul_nonneg hB4.le (mul_nonneg hK.le (Real.log_nonneg hc1'.le))) hlam0.le
    have h2 : B4 * (P.Kδ * Real.log c) * c ^ (-(2 / 3) : ℝ) ≤ 3 * B4 * P.Kδ * zc := by
      rw [hzc2]
      have := mul_le_mul_of_nonneg_left hlogz (by positivity : 0 ≤ B4 * P.Kδ)
      nlinarith only [this]
    have h3 : lam c ≤ kTip ^ (-(2 / 3) : ℝ) * zc := by
      rw [hlam]; exact mul_le_mul_of_nonneg_left (by nlinarith only [hzc1, hzc0]) hkn.le
    have h4 : B4 * (P.Kδ * Real.log c) * c ^ (-(2 / 3) : ℝ) + c ^ (-(1 / 3) : ℝ) + lam c + c ^ (-1 : ℝ) * Real.log c ≤
        M1 * zc := by
      rw [hM1]; nlinarith only [h2, h3, hlogc3, hzc0]
    have h5 : P.CI * (M1 * zc) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hzcε1 (by positivity : 0 ≤ P.CI * M1)
      rw [mul_one_div_cancel (by positivity)] at this
      linarith only [this]
    have h6 := mul_le_mul_of_nonneg_left (h1.trans h4) (by positivity : 0 ≤ P.CI)
    calc P.CI * Θ * _ = P.CI * (Θ * _) := by ring
      _ ≤ _ := h6
      _ ≤ 1 := h5
  -- C_I S_2 ≤ λ k^{2/3}
  obtain ⟨hS2p, hS2⟩ := S2_le (c := c) (k := (k : ℝ)) (τ := tauReg P.toCutoffParams c (aOfX x)) hc0 hk1
    (by have := (Nat.cast_le (α := ℝ)).mpr hkN
        have h2 : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by have := P.ν0_pos; positivity)
        have h3 : P.ν0 * c ≤ c := by have := P.ν0_lt_one; nlinarith only [this, hc0]
        linarith only [this, h2, h3]) hτ0.le hzc1
  have hS2' : P.CI * (c ^ (-(2 / 3) : ℝ) * tauReg P.toCutoffParams c (aOfX x) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
      c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) + c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) +
      c ^ (-2 : ℝ) * (k : ℝ)) ≤ lam c * (k : ℝ) ^ (2 / 3 : ℝ) := by
    have hτz : tauReg P.toCutoffParams c (aOfX x) ≤ 3 * Cσ * P.Kδ * zc := by
      refine hτu.trans ?_
      rw [hzc2]
      have := mul_le_mul_of_nonneg_left hlogz (by positivity : 0 ≤ Cσ * P.Kδ)
      nlinarith only [this]
    have h1 : (tauReg P.toCutoffParams c (aOfX x) + 3 * zc) ≤ M2 * zc := by rw [hM2]; nlinarith only [hτz]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (zc * zk) ^ 2)
    have h3 := mul_le_mul_of_nonneg_left (hS2.trans h2) (by positivity : 0 ≤ P.CI)
    have h4 : P.CI * ((zc * zk) ^ 2 * (M2 * zc)) = (zc * zk) ^ 2 * (P.CI * M2 * zc) := by ring
    have h5 : P.CI * M2 * zc ≤ kTip ^ (-(2 / 3) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hzcε2 (by positivity : 0 ≤ P.CI * M2)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith only [this]
    have h6 : (zc * zk) ^ 2 * (P.CI * M2 * zc) ≤ (zc * zk) ^ 2 * kTip ^ (-(2 / 3) : ℝ) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    rw [hZeq]
    linarith only [h3, h4, h6]
  -- assemble
  have hcosh := coshm1Of_mid_eq D P c k (by omega) hkN
  rw [← hxdef] at hcosh
  rw [← hRdef, ← hA, ← hΘ] at hcosh
  have hS1nn : 0 ≤ (k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
      lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c := by
    have h1 := Real.log_nonneg hc1'.le
    have h2 : 0 ≤ (k : ℝ) ^ (-2 : ℝ) := (Real.rpow_pos_of_pos hk0 _).le
    have h3 : 0 ≤ (k : ℝ) ^ (-(2 / 3) : ℝ) := (Real.rpow_pos_of_pos hk0 _).le
    have h4 : 0 ≤ (k : ℝ) ^ (-(1 / 3) : ℝ) := (Real.rpow_pos_of_pos hk0 _).le
    have h5 : 0 ≤ c ^ (-1 : ℝ) := (Real.rpow_pos_of_pos hc0 _).le
    exact add_nonneg (add_nonneg (add_nonneg h2 (mul_nonneg hzc0.le h3)) (mul_nonneg hlam0.le h4)) (mul_nonneg h5 h1)
  obtain ⟨hpos, hle⟩ := core_bounds hΥ0 hΥM' hR0 hΘ0 hΘ1 hq' hCI hS1nn hS2p hS1 hS2'
  rw [← hcosh] at hpos hle
  -- the size of R
  have hy2 := yOfX_sq_le' hxi hr1
  rw [← hCy] at hy2
  have hRx : R ≤ 7 * Cy * (x - xiStar) := by nlinarith only [hR7, hy2]
  have hs_up : airySite k ≤ Cs' * (k : ℝ) ^ (2 / 3 : ℝ) := (hsite k hk2).2
  have hRa : 3 * R + lam c * (k : ℝ) ^ (2 / 3 : ℝ) ≤ (42 * Cy * Cs' + 1) * (lam c * (k : ℝ) ^ (2 / 3 : ℝ)) := by
    have h1 : x - xiStar ≤ 2 * (lam c * (Cs' * (k : ℝ) ^ (2 / 3 : ℝ))) := by
      have := mul_le_mul_of_nonneg_left hs_up hlam0.le
      linarith only [hx2, this]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 7 * Cy)
    nlinarith only [hRx, h2]
  have hRb : 3 * R + lam c * (k : ℝ) ^ (2 / 3 : ℝ) ≤ (84 * Cy + 1) * ustar := by
    have h1 : x - xiStar ≤ 4 * ustar := by linarith only [hx2, hlams, hu]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 7 * Cy)
    nlinarith only [hRx, h2, hZu]
  have hr_le1 : coshm1Of D P c k ≤ 1 := by
    have h1 := hle.trans (mul_le_mul_of_nonneg_left hRb hΥM.le)
    have h2 : ΥM * ((84 * Cy + 1) * ustar) ≤ 1 := by
      have : ustar * (ΥM * (84 * Cy + 1)) ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hus3; exact hus3
      nlinarith only [this]
    linarith only [h1, h2]
  refine ⟨hpos, ?_, ?_⟩
  · unfold etaOf
    apply eta_lt_quarter hpos
    have h1 := one_add_sqrt_two_lt_cosh
    have h2 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    linarith only [h1, h2, hr_le1]
  · have h1 := eta_sq_le hpos
    have hZ0 : 0 ≤ lam c * (k : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have h2 := hle.trans (mul_le_mul_of_nonneg_left hRa hΥM.le)
    have h3 : etaOf D P c k ^ 2 ≤ coshm1Of D P c k := by
      refine h1.trans ?_
      have h0 := hpos.le
      have h9 : 9 ≤ π ^ 2 := by nlinarith only [Real.pi_gt_three]
      rw [div_le_iff₀ (by positivity)]; nlinarith only [h0, h9]
    have h4 : ΥM * ((42 * Cy * Cs' + 1) * (lam c * (k : ℝ) ^ (2 / 3 : ℝ))) ≤
        (1 + ΥM * (42 * Cy * Cs' + 1)) * lam c * (k : ℝ) ^ (2 / 3 : ℝ) := by
      nlinarith only [hZ0]
    linarith only [h3, h2, h4]

/-- **The middle-band heights** (`E1`, twelfth and thirteenth conjuncts for `n_0 < k ≤ N_split`),
Virasoro instance of `e1MiddleBandOf`.  Class: proved. -/
theorem e1MiddleBand : E1MiddleBand := by
  obtain ⟨νM, hνM, KminM, CIlinM, n0minM, hM⟩ := e1MiddleBandOf virasoroUpperDatum
  have hkt := kTip_pos
  refine ⟨min νM (kTip / 10), lt_min hνM (by positivity), KminM, CIlinM, n0minM, fun P0 hν0 hK0 => ?_⟩
  obtain ⟨C, hC, hMP⟩ := hM P0 (hν0.trans (min_le_left _ _)) hK0
  obtain ⟨c1m, hc1m, hm⟩ := mid_point P0 (hν0.trans (min_le_right _ _))
  refine ⟨C, hC, fun P hPP hCI hn0 => ?_⟩
  subst hPP
  obtain ⟨c1, hc1⟩ := hMP P rfl hCI hn0
  refine ⟨max c1 (max c1m 1), fun c hc k hk hkN => ?_⟩
  have hcpos : 0 < c := by have := ((le_max_right c1m 1).trans (le_max_right c1 _)).trans hc; linarith
  have hk2 : 2 ≤ k := by have := P.two_le_n0; omega
  have hk1 : (1 / 2 : ℝ) ≤ (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hsh := (chiSh_spec_half P.toCutoffParams hcpos hk1).1.le
  have hct := (hm c (((le_max_left c1m 1).trans (le_max_right c1 _)).trans hc) k hk2 hkN).1.le
  rw [← coshm1Of_virasoro_mid P c hsh hct, ← etaOf_virasoro_mid P c hsh hct]
  exact hc1 c ((le_max_left _ _).trans hc) k hk hkN

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.e1MiddleBandOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e1MiddleBandOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.e1MiddleBand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e1MiddleBand

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
