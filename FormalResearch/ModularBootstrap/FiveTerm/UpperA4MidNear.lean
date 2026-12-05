module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidShell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearW

/-!
# FIVE-U assembly A4: `E8cellMidNear` (the near-`N` Mid cells, sharp comb)

Repair (B) of FIVEU_DESIGN §5 ("C13 (3), Mid cells near `N_split`").  For the cells `3N/4 < n ≤ N` the comparison weight is the
SHARP (`C_buf`) weight `ws = ρ η♯²`, and the effective width is `ε'_k = √min(ε_{k,u}², ws_k)`: `ε'_k² = ws_k` for `N < 2k`, `k ≤ N`
(`coshm1_ge_II`, exact one-sided) and `|ε'_k² - ws_k| ≤ |ε_{k,u}² - ws_k| ≤ C_h c⁻¹ log c t'(k)²` for `N < k ≤ 2N` (`high_close`).
Because `ε'_k ≤ ε_{k,u}` termwise, `Re W ≥` the comb-formula with `ε'`.  The bracket is
`Ai(-v)² pref + ½ AbaseWtip · coshm1II(χ̃_n)`, with `coshm1II` the sharp height; the constants are `P_0`-only, with NO `C'` and NO `C_I`.
Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNear

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE8
  UpperA4MidAux UpperA4MidAll UpperA4MidNearW UpperA4MidPts UpperE6

/-- The relative error of `E8cellMidNear`: `C (n^{-2} + λ n^{-1/3} + c⁻¹ log c + |v - |a_n|| n^{-2/3})`
(`P_0`-constant; no buffer-jump term). -/
noncomputable def cellRelErrNear (C : ℝ) (c : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
    abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ))

/-- **`E8cellMidNear`**: the pointwise cell floor on the near-`N` cells `3N/4 < n ≤ N`, with the SHARP height
`coshm1II(χ̃_n)` (the `C_buf` comb) in place of `coshm1 n`; no `C'`, no `C_I`. -/
def E8cellMidNear (_rs C _C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  ∀ n : ℕ, 3 * Nsplit P.toCutoffParams c < 4 * n → n ≤ Nsplit P.toCutoffParams c → ∀ v : ℝ, AiryCell n v →
    |airyZero 1| + d ≤ v →
    (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
        1 / 2 * AbaseWtip d v * coshm1II P c (chiTilde P.toCutoffParams c (n : ℝ))) * (1 - cellRelErrNear C c n v) ≤
      (Wtip P c d ((-v : ℝ) : ℂ)).re

lemma sinh_arcosh_gen {r : ℝ} (h : 0 < r) :
    r = 2 * Real.sinh (π * (Real.arcosh (1 + r) / (2 * π))) ^ 2 := by
  have hpi := Real.pi_pos
  have h1 : Real.cosh (2 * π * (Real.arcosh (1 + r) / (2 * π))) = 1 + r := by
    rw [show 2 * π * (Real.arcosh (1 + r) / (2 * π)) = Real.arcosh (1 + r) by field_simp]
    exact Real.cosh_arcosh (by linarith)
  have h2 : Real.cosh (2 * π * (Real.arcosh (1 + r) / (2 * π))) =
      1 + 2 * Real.sinh (π * (Real.arcosh (1 + r) / (2 * π))) ^ 2 := by
    rw [show 2 * π * (Real.arcosh (1 + r) / (2 * π)) = 2 * (π * (Real.arcosh (1 + r) / (2 * π))) by ring,
      Real.cosh_two_mul, Real.cosh_sq]; ring
  linarith only [h1, h2]

lemma etaSharp_sinh {P : UpperParams} {c a : ℝ} (h : 0 < coshm1II P c (chiTilde P.toCutoffParams c a)) :
    coshm1II P c (chiTilde P.toCutoffParams c a) = 2 * Real.sinh (π * etaSharp P c a) ^ 2 := by
  unfold etaSharp
  exact sinh_arcosh_gen h

/-- The datum form of `etaSharp_sinh`: the sharp height over `D` is `2 sinh²(π η♯^{(D)})`. -/
lemma etaSharpOf_sinh (D : OuterStrip.UpperDatum) {P : UpperParams} {c a : ℝ}
    (h : 0 < coshm1II P c (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c a)) :
    coshm1II P c (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c a) =
      2 * Real.sinh (π * UpperE6.etaSharpOf D.toOuterTipDatum P c a) ^ 2 := by
  unfold UpperE6.etaSharpOf
  exact sinh_arcosh_gen h

lemma etaSharp_nonneg {P : UpperParams} {c a : ℝ} (h : 0 ≤ coshm1II P c (chiTilde P.toCutoffParams c a)) :
    0 ≤ etaSharp P c a := by
  unfold etaSharp
  exact div_nonneg (Real.arcosh_nonneg (by linarith)) (by positivity)

/-- The datum form of `etaSharp_nonneg`. -/
lemma etaSharpOf_nonneg (D : OuterStrip.UpperDatum) {P : UpperParams} {c a : ℝ}
    (h : 0 ≤ coshm1II P c (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c a)) :
    0 ≤ UpperE6.etaSharpOf D.toOuterTipDatum P c a := by
  unfold UpperE6.etaSharpOf
  exact div_nonneg (Real.arcosh_nonneg (by linarith)) (by positivity)

lemma eta_nonneg' (P : UpperParams) (c : ℝ) (k : ℕ) : 0 ≤ eta P c k := by
  unfold eta etaOfCoshm1
  exact div_nonneg (Real.arcosh_nonneg (by linarith only [le_max_right (coshm1 P c k) 0])) (by positivity)

lemma slot_near {A B0 B Ch Ea C Kn a b e J H q m : ℝ} (hA : 0 ≤ A) (hB0 : 0 ≤ B0) (hB : 0 ≤ B) (hCh : 0 ≤ Ch)
    (hEa : 0 ≤ Ea) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hH : 0 ≤ H) (hKn : 0 ≤ Kn)
    (hq : q ≤ Kn * e) (hq0 : 0 ≤ q) (hm : 1 ≤ m) (hJ : J ≤ 2 * b)
    (hC : 2 * (A + 2 * B0 + Ea + B * Ch * (1 + Kn)) ≤ C) :
    2 * (A * (a + b + e) + Ea * H + B * Ch * (e + q) / m + B0 * J) ≤ C * (a + b + e + H) := by
  have h1 : B * Ch * (e + q) / m ≤ B * Ch * ((1 + Kn) * e) := by
    have hBC : 0 ≤ B * Ch := mul_nonneg hB hCh
    have : (e + q) / m ≤ (1 + Kn) * e := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [hq, hm, he, hq0]
    calc B * Ch * (e + q) / m = B * Ch * ((e + q) / m) := by ring
      _ ≤ B * Ch * ((1 + Kn) * e) := mul_le_mul_of_nonneg_left this hBC
  have h2 : B0 * J ≤ B0 * (2 * b) := mul_le_mul_of_nonneg_left hJ hB0
  have hs : 0 ≤ a + b + e + H := by positivity
  have h3 := mul_le_mul_of_nonneg_right hC hs
  have h4 : 0 ≤ A * (a + b + e) := by positivity
  have h5 : 0 ≤ B * Ch * (1 + Kn) := by positivity
  nlinarith only [h1, h2, h3, mul_nonneg h5 he, mul_nonneg hA (add_nonneg (add_nonneg ha hb) he), mul_nonneg hEa hH,
    mul_nonneg hB0 hb, mul_nonneg h5 (add_nonneg (add_nonneg ha hb) hH), mul_nonneg hB0 ha, mul_nonneg hB0 he,
    mul_nonneg hB0 hH, mul_nonneg hEa ha, mul_nonneg hEa hb, mul_nonneg hEa he, mul_nonneg hA hH]

/-- The datum form of `E8cellMidNear` (near-`N` cells with the sharp height `coshm1II(χ̃_n^{(D)})`, over `D`). -/
def E8cellMidNearOf (D : OuterStrip.UpperDatum) (_rs C _C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  ∀ n : ℕ, 3 * Nsplit P.toCutoffParams c < 4 * n → n ≤ Nsplit P.toCutoffParams c → ∀ v : ℝ, AiryCell n v →
    |airyZero 1| + d ≤ v →
    (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
        1 / 2 * AbaseWtip d v * coshm1II P c (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ))) * (1 - cellRelErrNear C c n v) ≤
      (UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)).re


/-- The sequence-level cell floor with an effective width `ew` over `D`: `mid_pt_all_gen` on the datum sites
`uSiteOf D`, widths `epsUOf D` (`mid_pt_all_genU`). -/
theorem mid_pt_all_ewOf (D : OuterStrip.UpperDatum) {C0 C1 Cs CT Ca K a0 : ℝ} {na : ℕ} (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1)
    (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca) (hK : 0 ≤ K) :
    ∃ n1 A B B0 Ea : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ B0 ∧ 0 ≤ Ea ∧
      ∀ (P : UpperParams) (c Cθ : ℝ) (t t1 t2 t3 w w1 w2 : ℝ → ℝ) (n : ℕ) (d v : ℝ) (ew : ℕ → ℝ) (η cm : ℝ),
        0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c → 3 * a0 ≤ (P.n0 : ℝ) →
        ScaleHyp t t1 t2 t3 C0 →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → t k = -UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k) →
        WeightHyp w w1 w2 C0 →
        (∀ k : ℕ, P.n0 < k → n - n / 3 ≤ k → k ≤ Nsplit P.toCutoffParams c →
          w (k : ℝ) = ew k ^ 2) →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < k → 2 * k ≤ 3 * Nsplit P.toCutoffParams c →
          |w (k : ℝ) - ew k ^ 2| ≤
            Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * t1 (k : ℝ) ^ 2) →
        ew n = t1 (n : ℝ) / deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (n : ℝ) * (η * UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ)) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → ew k ^ 2 ≤ UpperE8.epsUOf D P c k ^ 2) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        (∀ k : ℕ, ew k ^ 2 ≤ Cs * lam c) →
        5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
            (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * (Cs * lam c) ^ 2 ≤
          K * (c⁻¹ * Real.log c) →
        K * (c⁻¹ * Real.log c) ≤ 1 →
        (∀ m : ℕ, na ≤ m → |1 / airyAi' (airyZero m) ^ 2 - kappaComb * airySite1 m| ≤
          Ca * (m : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 m)) →
        n1 ≤ (n : ℝ) → n ≤ Nsplit P.toCutoffParams c → P.n0 < n →
        0 < cm → 0 ≤ η → cm = 2 * Real.sinh (π * η) ^ 2 → η < 1 / 4 →
        η ^ 2 ≤ C1 * lam c * (n : ℝ) ^ (2 / 3 : ℝ) →
        0 < UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c n →
        |deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n / UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c n - 1| ≤
          CT * (n : ℝ) ^ (-2 : ℝ) →
        A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) ≤ 1 / 2 →
        AiryCell n v → 0 ≤ v - |airyZero 1| - d →
        (1 - (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)))) *
          (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
            1 / 2 * AbaseWtip d v * cm) ≤
        (UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)).re := by
  obtain ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, h⟩ := mid_pt_all_genU (C0 := C0) (C1 := C1) (Cs := Cs) (CT := CT)
    (Ca := Ca) (K := K) (a0 := a0) (na := na) hC0 ha0 hC1 hCs hCT hCa hK
  refine ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, ?_⟩
  intro P c Cθ t t1 t2 t3 w w1 w2 n d v ew η cm hCθ hν hc h3a hS hnode hW hwex hwbr hxd hesm hdisp
  exact h P c Cθ t t1 t2 t3 w w1 w2 n d v ew η cm (UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c)
    (UpperE8.epsUOf D P c) (deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (n : ℝ))
    (UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ)) (UpperE8.wtip_tail_hypOf D P c)
    (fun k _ hk => by unfold UpperE8.uSiteOf; rw [if_pos hk])
    (fun k hk => by unfold UpperE8.epsUOf; rw [if_neg (fun h => absurd h.2 (by omega))]) hCθ hν hc h3a hS hnode hW hwex hwbr hxd hesm hdisp
    (fun m h3 h4 hA => UpperE8.t1_rel_airyOf D.toOuterTipDatum hC0 hS P.toCutoffParams c hnode (Cd := Cs) (Λ := lam c) hdisp
      (n := m) h3 h4 hA)

set_option maxHeartbeats 4000000 in
/-- **`E8cellMidNearOf D`** (class: proved): the datum form of `e8cellMidNear`, the pointwise cell floor on the near-`N`
cells with the sharp height over `D : UpperDatum`. -/
theorem e8cellMidNearOf (D : OuterStrip.UpperDatum) : UniformEstBuf (E8cellMidNearOf D) := by
  obtain ⟨r1, hr1, hE1⟩ := UpperE1.e1Of D
  obtain ⟨r2, hr2, hS3⟩ := UpperE8.site_data3Of D
  obtain ⟨νw, hνw, hnw⟩ := near_weightOf D
  obtain ⟨νg, hνg, Kg, hge⟩ := UpperE6.coshm1Of_ge_II D
  obtain ⟨Ca, hCa, na, hinv⟩ := inv_airyAi'_sq_close
  have hkt := kTip_pos
  refine ⟨min r1 r2, lt_min hr1 hr2, fun rs hrs hrs' => ?_⟩
  obtain ⟨R1, hR1, hP1⟩ := hE1 rs hrs (hrs'.trans (min_le_left _ _))
  obtain ⟨R2, hR2, hP2⟩ := hS3 rs hrs (hrs'.trans (min_le_right _ _))
  refine ⟨⟨min (min R1.ν0max R2.ν0max) (min (min νw νg) (kTip / 10)),
    fun ν => max (max (R1.Kmin ν) (R2.Kmin ν)) (Kg ν), max (max R1.CIlin R2.CIlin) 8,
    max R1.n0min R2.n0min⟩,
    lt_min (lt_min hR1 hR2) (lt_min (lt_min hνw hνg) (by positivity)), fun P0 hP0 => ?_⟩
  have hν1 : P0.ν0 ≤ R1.ν0max := hP0.1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hν2 : P0.ν0 ≤ R2.ν0max := hP0.1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hνw0 : P0.ν0 ≤ νw := hP0.1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hνg0 : P0.ν0 ≤ νg := hP0.1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hν10 : P0.ν0 ≤ kTip / 10 := hP0.1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hok1 : R1.ok0 P0 := ⟨hν1, (le_max_left _ _).trans ((le_max_left _ _).trans hP0.2)⟩
  have hok2 : R2.ok0 P0 := ⟨hν2, (le_max_right _ _).trans ((le_max_left _ _).trans hP0.2)⟩
  obtain ⟨CE, hCE, hPE⟩ := hP1 P0 hok1
  obtain ⟨Cs, hCs, hPS⟩ := hP2 P0 hok2
  obtain ⟨C0w, hC0w, Ch, hCh, hnwP⟩ := hnw P0 hνw0
  obtain ⟨K0, c1l, hK0, hc1l, hlam⟩ := lam_eps_bounds P0
  obtain ⟨c1j, hc1j, hjet⟩ := UpperE1.chiShOf_jet D.toOuterStripDatum P0
  obtain ⟨c1q, hc1q, hq⟩ := UpperE1.McOf_pos_quantile D.toOuterStripDatum P0
  have hν0 := P0.ν0_pos
  have hCs0 : 0 ≤ Cs := by linarith only [hCs]
  have hCE0 : 0 ≤ CE := by linarith only [hCE]
  set K : ℝ := (5 * Cs + 40 * Cs ^ 2 + 1) * K0 with hKdef
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  set Kn : ℝ := 2 / P0.ν0 with hKndef
  have hKn : 0 ≤ Kn := by rw [hKndef]; positivity
  set CT : ℝ := CE * (1 + (2 * P0.ν0) ^ (2 / 3 : ℝ)) with hCTdef
  have hCT : 0 ≤ CT := by rw [hCTdef]; positivity
  obtain ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, hmid⟩ := mid_pt_all_ewOf D (C0 := max C0w 400000) (C1 := CE) (Cs := Cs)
    (CT := CT) (Ca := Ca) (K := K) (a0 := 0) (na := na) (le_max_right _ _) le_rfl hCE0 hCs0 hCT hCa hK
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = 2 * (A + 2 * B0 + Ea + B * Ch * (1 + Kn)) + 1 + n1 ^ 2 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hCd]; nlinarith only [hA, hB0, hEa, sq_nonneg n1, mul_nonneg (mul_nonneg hB hCh) (by linarith only [hKn] : (0:ℝ) ≤ 1 + Kn)]
  refine ⟨C, hC1, fun P hPP hPR => ?_⟩
  subst hPP
  have hν : P.toCutoffParams.ν0 ≤ kTip := hν10.trans (by linarith only [hkt])
  have hKδ : Kg P.toCutoffParams.ν0 ≤ P.Kδ := (le_max_right _ _).trans hPR.1.2
  have hCI : 2 * P.Cbuf + 8 ≤ P.CI :=
    (add_le_add le_rfl (le_max_right _ _)).trans hPR.2.1
  refine ⟨0, le_rfl, fun Dr hD => ?_⟩
  have hR1ok : R1.ok P := ⟨hok1, (add_le_add le_rfl ((le_max_left _ _).trans (le_max_left _ _))).trans hPR.2.1,
    (le_max_left _ _).trans hPR.2.2⟩
  have hR2ok : R2.ok P := ⟨hok2, (add_le_add le_rfl ((le_max_right _ _).trans (le_max_left _ _))).trans hPR.2.1,
    (le_max_right _ _).trans hPR.2.2⟩
  obtain ⟨c0E, hEc⟩ := hPE P rfl hR1ok Dr hD
  obtain ⟨c0S, hSc⟩ := hPS P rfl hR2ok Dr hD
  obtain ⟨c1w, hc1w, hwP⟩ := hnwP P rfl
  obtain ⟨c1g, hc1g, hgeP⟩ := hge P hνg0 hKδ hCI
  obtain ⟨cK, hcK3, hcK⟩ := eps_le_of_large (show 0 < 1 / (16 * (K + 1)) by positivity)
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [Filter.eventually_ge_atTop c0E, Filter.eventually_ge_atTop c0S,
    Filter.eventually_ge_atTop c1w, Filter.eventually_ge_atTop c1g, Filter.eventually_ge_atTop c1j,
    Filter.eventually_ge_atTop c1q, Filter.eventually_ge_atTop c1l, Filter.eventually_ge_atTop cK,
    Filter.eventually_ge_atTop (2 / P.ν0), Filter.eventually_ge_atTop (6 * (P.n0 : ℝ) / P.ν0)] with
    c hcE hcS hcw hcg hcj hcq hcl hcK' hcN hcn d hd
  have hc3 : 3 ≤ c := hcK3.trans hcK'
  have hc1 : 1 ≤ c := by linarith only [hc3]
  have hc0 : 0 < c := by linarith only [hc3]
  have hν0P := P.ν0_pos
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hNle : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hlog1 := one_le_log_three hc3
  have hε0 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.2 hc0.le) (by linarith only [hlog1])
  have hSE := hEc c hcE d hd
  have hSS := hSc c hcS d hd
  dsimp only at hSE hSS
  obtain ⟨-, -, -, -, hEt, -, -, -, hI, hJ, -, -⟩ := hSE
  obtain ⟨hdisp, hAe, hAq⟩ := hSS
  obtain ⟨t, t1, t2, t3, hS, hts2, hchip, hIIpos, hxdall, ws, ws1, ws2, hW, hwsk, hwcl⟩ := hwP c hcw
  have hlc := hlam c hcl
  have hεK : c⁻¹ * Real.log c ≤ 1 / (16 * (K + 1)) := hcK c hcK'
  have hKε16 : K * (c⁻¹ * Real.log c) ≤ 1 / 16 := by
    calc K * (c⁻¹ * Real.log c) ≤ K * (1 / (16 * (K + 1))) := mul_le_mul_of_nonneg_left hεK hK
      _ ≤ 1 / 16 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hK]
  have hS5 : 5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
          (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) + 40 * (Cs * lam c) ^ 2 ≤
        K * (c⁻¹ * Real.log c) := by
    obtain ⟨hX, hY⟩ := hlc
    have e : 5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
          (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) + 40 * (Cs * lam c) ^ 2 =
        5 * Cs * (lam c * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
          (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ)))) + 40 * Cs ^ 2 * lam c ^ 2 := by ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 5 * Cs)
    have h2 := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 40 * Cs ^ 2)
    have h3 : 0 ≤ K0 * (c⁻¹ * Real.log c) := mul_nonneg hK0 hε0
    rw [hKdef]
    nlinarith only [h1, h2, h3, hε0, hK0, mul_nonneg hK0 hε0, hCs0]
  have hSb : 4 * (5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
      (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) + 40 * (Cs * lam c) ^ 2) ≤ 1 / 4 := by
    linarith only [hS5, hKε16]
  have hCs' : 0 ≤ Cs * lam c := mul_nonneg hCs0 (lam_pos' hc0).le
  -- the per-cell data
  have hper : ∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c → 0 < OuterStrip.coshm1Of D P c k ∧ OuterStrip.etaOf D P c k < 1 / 4 ∧
      OuterStrip.etaOf D P c k ^ 2 ≤ CE * lam c * (k : ℝ) ^ (2 / 3 : ℝ) ∧ 0 < UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c k ∧
      |deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) k / UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c k - 1| ≤ CT * (k : ℝ) ^ (-2 : ℝ) := by
    intro k hk hk2N
    have hk2 : 2 ≤ k := by have := P.two_le_n0; omega
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hk0 : (0 : ℝ) < k := by linarith only [hk1r]
    obtain ⟨hco, hη, -⟩ := hI k hk2
    refine ⟨hco, hη, hJ k hk hk2N, ?_, ?_⟩
    · have := (hq c hcq (k : ℝ) (by linarith only [hk1r])).2.2.2
      unfold UpperE1.xj1Of
      exact inv_pos.2 this
    · have hd := (hjet c hcj (k : ℝ) (by linarith only [hk1r])).1.deriv
      have hk2Nr : (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hk2N
      have ht := (hEt (k : ℝ) hk1r (by linarith only [hk2Nr])).2.1
      rw [hd] at ht
      have hcv := taper_conv (a := (k : ℝ)) (c := c) (κ := 2 * P.ν0) hk0 hc0 (by positivity)
        (by nlinarith only [hk2Nr, hNle])
      refine ht.trans ?_
      have hp : 0 ≤ (k : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg hk0.le _
      calc CE * ((k : ℝ) ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(4 / 3) : ℝ))
          ≤ CE * ((k : ℝ) ^ (-2 : ℝ) + (2 * P.ν0) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hcv]) hCE0
        _ = CT * (k : ℝ) ^ (-2 : ℝ) := by rw [hCTdef]; ring
  have hKnc : 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2 ≤ Kn * (c⁻¹ * Real.log c) := by
    have hNp : (0 : ℝ) < (Nsplit P.toCutoffParams c : ℝ) := by linarith only [hNge.1]
    have h1 : 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2 ≤ 1 / (Nsplit P.toCutoffParams c : ℝ) := by
      apply one_div_le_one_div_of_le hNp
      nlinarith only [hNge.1]
    have h1' : 1 / (Nsplit P.toCutoffParams c : ℝ) ≤ 1 / (P.ν0 * c / 2) :=
      one_div_le_one_div_of_le (by positivity) hNge.2
    have h2 : 1 / (P.ν0 * c / 2) = (2 / P.ν0) * c⁻¹ := by field_simp
    have h3 : c⁻¹ ≤ c⁻¹ * Real.log c := by
      have : 0 ≤ c⁻¹ := inv_nonneg.2 hc0.le
      nlinarith only [this, hlog1]
    have hKn2 : Kn = 2 / P.ν0 := rfl
    rw [hKn2]
    calc 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2 ≤ (2 / P.ν0) * c⁻¹ := by linarith only [h1, h1', h2]
      _ ≤ 2 / P.ν0 * (c⁻¹ * Real.log c) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hrpow : c ^ (-1 : ℝ) = c⁻¹ := Real.rpow_neg_one c
  have hAk : ∀ k : ℕ, UpperE8.epsUOf D P c k ^ 2 ≤ Cs * lam c := fun k => by
    by_cases hk : 2 ≤ k
    · exact hAe k hk
    · have : UpperE8.epsUOf D P c k = 0 := by
        have h : ¬(2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c) := fun h => hk h.1
        simp only [UpperE8.epsUOf, h, ite_false]
      rw [this, zero_pow two_ne_zero]; exact hCs'
  -- the comparison width `ε' = √min(ε_u², ws)`
  have hsle : ∀ k : ℕ, Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c → 2 ≤ k →
      ws (k : ℝ) ≤ UpperE8.epsUOf D P c k ^ 2 := by
    intro k hk hkN hk2
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hη := etaSharpOf_sq_le_etaOf D P c k (hgeP c hcg k hk hkN) (hIIpos (k : ℝ) hk1r)
    rw [hwsk k (by omega), hxdall k hk2 (by omega)]
    calc (t1 (k : ℝ) / deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ)) ^ 2 * UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 *
          UpperE6.etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2
        ≤ (t1 (k : ℝ) / deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ)) ^ 2 * UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 *
          OuterStrip.etaOf D P c k ^ 2 := mul_le_mul_of_nonneg_left hη (by positivity)
      _ = _ := by ring
  obtain ⟨ew, hewd⟩ : ∃ ew : ℕ → ℝ, ∀ k, ew k = Real.sqrt (min (UpperE8.epsUOf D P c k ^ 2) (ws (k : ℝ))) :=
    ⟨_, fun _ => rfl⟩
  have hew_le : ∀ k : ℕ, ew k ^ 2 ≤ UpperE8.epsUOf D P c k ^ 2 := fun k => by
    rw [hewd]
    by_cases h : 0 ≤ min (UpperE8.epsUOf D P c k ^ 2) (ws (k : ℝ))
    · rw [Real.sq_sqrt h]; exact min_le_left _ _
    · rw [Real.sqrt_eq_zero_of_nonpos (not_le.1 h).le, zero_pow two_ne_zero]; exact sq_nonneg _
  have hew_sq : ∀ k : ℕ, 1 ≤ k → ew k ^ 2 = min (UpperE8.epsUOf D P c k ^ 2) (ws (k : ℝ)) := fun k hk => by
    rw [hewd, Real.sq_sqrt]
    exact le_min (sq_nonneg _) (hW.pos _ (by exact_mod_cast hk)).le
  have hew_ws : ∀ k : ℕ, Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c → 2 ≤ k →
      ew k ^ 2 = ws (k : ℝ) := fun k hk hkN hk2 => by
    rw [hew_sq k (by omega)]; exact min_eq_right (hsle k hk hkN hk2)
  -- the cell claim
  intro n hn4 hnN v hv hpref'
  have hn4r : (3 : ℝ) * Nsplit P.toCutoffParams c < 4 * n := by exact_mod_cast hn4
  have hnNr : (n : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hnN
  have hn6 : 6 * (P.n0 : ℝ) ≤ P.ν0 * c := by
    have := hcn; rw [div_le_iff₀ hν0P] at this; linarith only [this, mul_comm c P.ν0]
  have hn0P2 : (2 : ℝ) ≤ P.n0 := by exact_mod_cast P.two_le_n0
  have hn2n0 : 2 * (P.n0 : ℝ) ≤ n := by nlinarith only [hn4r, hNge.2, hn6, hn0P2]
  have hnn0 : P.n0 < n := by
    have : (P.n0 : ℝ) < n := by linarith only [hn2n0, hn0P2]
    exact_mod_cast this
  have hn2 : 2 ≤ n := by have := P.two_le_n0; omega
  have hn0r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpref : 0 ≤ v - |airyZero 1| - d := by linarith only [hpref']
  have hmm : 1 ≤ (Nsplit P.toCutoffParams c : ℝ) - n + 1 := by linarith only [hnNr]
  have hmm0 : 0 < (Nsplit P.toCutoffParams c : ℝ) - n + 1 := by linarith only [hmm]
  have hmn : 0 < (n : ℝ) - P.n0 := by linarith only [hn2n0, hn0P2]
  obtain ⟨hcosh0, hη4, hη2, hxj, hq'⟩ := hper n hnn0 (by omega)
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hII : coshm1II P c (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ)) ≤ OuterStrip.coshm1Of D P c n :=
    hgeP c hcg n (by omega) hnN
  have hcm : 0 < coshm1II P c (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ)) := hIIpos (n : ℝ) hn1r
  have hηs := etaSharpOf_sq_le_etaOf D P c n hII hcm
  have hηs0 := etaSharpOf_nonneg D (P := P) (c := c) (a := (n : ℝ)) hcm.le
  have hη0' : 0 ≤ OuterStrip.etaOf D P c n := by
    unfold OuterStrip.etaOf etaOfCoshm1
    exact div_nonneg (Real.arcosh_nonneg (by linarith only [le_max_right (OuterStrip.coshm1Of D P c n) 0])) (by positivity)
  have hηs4 : UpperE6.etaSharpOf D.toOuterTipDatum P c (n : ℝ) < 1 / 4 := by
    by_contra h
    push_neg at h
    nlinarith only [h, hηs, hη4, hη0']
  have hηs2 : UpperE6.etaSharpOf D.toOuterTipDatum P c (n : ℝ) ^ 2 ≤ CE * lam c * (n : ℝ) ^ (2 / 3 : ℝ) := hηs.trans hη2
  have hcmη := etaSharpOf_sinh D (P := P) (c := c) (a := (n : ℝ)) hcm
  have ha : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg hn0r.le _
  have hb : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := mul_nonneg (lam_pos' hc0).le (Real.rpow_nonneg hn0r.le _)
  have hH0 : 0 ≤ abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ) :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hn0r.le _)
  have hJ0 : 0 ≤ lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) :=
    div_nonneg (mul_nonneg (lam_pos' hc0).le (Real.rpow_nonneg hn0r.le _)) hmn.le
  have hJb : lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) ≤ 2 * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by
    have h1 : lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) ≤ lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (lam_pos' hc0).le (Real.rpow_nonneg hn0r.le _)) (by positivity)
        (by linarith only [hn2n0])
    have e : lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) / 2) = 2 * (lam c * ((n : ℝ) ^ (2 / 3 : ℝ) / n)) := by
      field_simp
    rw [e, rpow_two_thirds_div hn0r] at h1
    exact h1
  have hvpos : 0 < v := by
    obtain ⟨h1, -⟩ := hv
    have : 0 < |airyZero (n - 1)| := abs_pos.2 (airyZero_neg (n - 1)).ne
    have : 0 < |airyZero n| := abs_pos.2 (airyZero_neg n).ne
    linarith only [h1, ‹0 < |airyZero (n - 1)|›, this]
  have hX : 0 ≤ airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
      1 / 2 * AbaseWtip d v * coshm1II P c (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ)) := by
    have hpref0 : 0 ≤ (v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2 := by positivity
    have : 0 ≤ AbaseWtip d v := by unfold AbaseWtip; positivity
    have := hcm.le
    positivity
  have hW0 := wtip_re_nonneg_cellOf D P c d hn2 hnN hCs' (fun k hk => hdisp k (by omega)) hSb hv hpref
  unfold cellRelErrNear
  have hCe0 : 0 ≤ C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
      abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by
    have : 0 ≤ C := by linarith only [hC1]
    positivity
  have hslot := slot_near (A := A) (B0 := B0) (B := B) (Ch := Ch) (Ea := Ea) (C := C) (Kn := Kn)
    (a := (n : ℝ) ^ (-2 : ℝ)) (b := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) (e := c⁻¹ * Real.log c)
    (J := lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0))
    (H := abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) (q := 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2)
    (m := (Nsplit P.toCutoffParams c : ℝ) - n + 1) hA hB0 hB hCh hEa ha hb hε0 hH0 hKn hKnc (by positivity) hmm hJb
    (by rw [hCd]; nlinarith only [hA, hB0, hEa, sq_nonneg n1])
  by_cases hn1 : n1 ≤ (n : ℝ)
  · by_cases hgate : A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
        B * Ch * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
          ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
        B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) ≤ 1 / 2
    · have hmain := hmid P c Ch t t1 t2 t3 ws ws1 ws2 n d v ew (UpperE6.etaSharpOf D.toOuterTipDatum P c (n : ℝ))
        (coshm1II P c (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ))) hCh hν hc1 (by have := Nat.cast_nonneg (α := ℝ) P.n0; linarith only [this])
        (scaleHyp_mono hS (le_max_left _ _)) hts2 (weightHyp_mono hW (le_max_left _ _))
        (fun k hk0 hk1 hk2 => (hew_ws k (by omega) hk2 (by omega)).symm)
        (fun k hk hk32 => by
          have hk2N : k ≤ 2 * Nsplit P.toCutoffParams c := by omega
          have hkk : 1 ≤ k := by omega
          have h1 := hwcl k hk hk2N
          rw [hew_sq k hkk]
          have hw0 := (hW.pos (k : ℝ) (by exact_mod_cast hkk)).le
          have e1 : |ws (k : ℝ) - min (UpperE8.epsUOf D P c k ^ 2) (ws (k : ℝ))| ≤ |ws (k : ℝ) - UpperE8.epsUOf D P c k ^ 2| := by
            rcases le_total (UpperE8.epsUOf D P c k ^ 2) (ws (k : ℝ)) with h | h
            · rw [min_eq_left h]
            · rw [min_eq_right h, sub_self, abs_zero]; exact abs_nonneg _
          have hw1 : 0 ≤ Ch * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2 := le_trans (abs_nonneg _) h1
          refine e1.trans (h1.trans ?_)
          rw [hrpow]
          have : 0 ≤ Ch * (1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * t1 (k : ℝ) ^ 2 := by positivity
          nlinarith only [this])
        (by
          have hXn : 0 ≤ t1 (n : ℝ) / deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (n : ℝ) *
              (UpperE6.etaSharpOf D.toOuterTipDatum P c (n : ℝ) * UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c n) :=
            mul_nonneg (div_nonneg (hS.pos _ hn1r).le (hchip _ hn1r).le) (mul_nonneg hηs0 hxj.le)
          have hsq : ew n ^ 2 = (t1 (n : ℝ) / deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (n : ℝ) *
              (UpperE6.etaSharpOf D.toOuterTipDatum P c (n : ℝ) * UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c n)) ^ 2 := by
            rw [hew_ws n (by omega) hnN hn2, hwsk n (by omega)]; ring
          have hew0 : 0 ≤ ew n := by rw [hewd]; exact Real.sqrt_nonneg _
          exact (sq_eq_sq₀ hew0 hXn).1 hsq)
        (fun k _ _ => hew_le k) hdisp (fun k => (hew_le k).trans (hAk k)) hS5 (by linarith only [hKε16]) hinv hn1 hnN
        hnn0 hcm hηs0 hcmη hηs4 hηs2 hxj hq' hgate hv hpref
      rw [mul_comm] at hmain
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hX) hmain
      have h1 : 0 ≤ Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := mul_nonneg hEa hH0
      nlinarith only [hslot, hCe0, hgate, h1]
    · push_neg at hgate
      have h1 : 0 ≤ Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := mul_nonneg hEa hH0
      have h2 : 1 < C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
          abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by
        nlinarith only [hslot, hgate, h1]
      have : (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
          1 / 2 * AbaseWtip d v * coshm1II P c (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ))) *
          (1 - C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
            abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hX (by linarith only [h2])
      linarith only [this, hW0]
  · push_neg at hn1
    have h2 : 1 ≤ C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
          abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by
      have hC0' : 0 ≤ C := by linarith only [hC1]
      have hn2' : (n : ℝ) ^ 2 ≤ n1 ^ 2 := by nlinarith only [hn1, hn0r]
      have hCn : 1 ≤ C * (n : ℝ) ^ (-2 : ℝ) := by
        rw [rpow_neg_two_eq hn0r, mul_one_div, le_div_iff₀ (by positivity)]
        have : n1 ^ 2 ≤ C := by rw [hCd]; nlinarith only [hA, hB0, hEa, mul_nonneg (mul_nonneg hB hCh) (by linarith only [hKn] : (0:ℝ) ≤ 1 + Kn)]
        linarith only [this, hn2']
      have h3 : C * (n : ℝ) ^ (-2 : ℝ) ≤ C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
          c⁻¹ * Real.log c + abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hb, hε0, hH0]) hC0'
      linarith only [hCn, h3]
    have : (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
          1 / 2 * AbaseWtip d v * coshm1II P c (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ))) *
          (1 - C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
            abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hX (by linarith only [h2])
    linarith only [this, hW0]


set_option maxHeartbeats 4000000 in
/-- **`E8cellMidNear`** (the Virasoro instance): `e8cellMidNearOf virasoroUpperDatum`, with `WtipOf` and `chiTildeOf` equal to
`Wtip` and `chiTilde` on the large-`c` range (`wtipOf_virasoro_eventually`, `chiTildeOf_virasoro_fun`). -/
theorem e8cellMidNear : UniformEstBuf E8cellMidNear := by
  obtain ⟨r0, hr0, hS⟩ := e8cellMidNearOf OuterStrip.virasoroUpperDatum
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨{ R with ν0max := min R.ν0max (kTip / 10) }, lt_min hR (by positivity), fun P0 hP0 => ?_⟩
  have hok0 : R.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hRP P0 hok0
  obtain ⟨cv, hcv, hvir⟩ := UpperE8.wtipOf_virasoro_eventually P0 hν
  refine ⟨C, hC, fun P hPP hRok => ?_⟩
  obtain ⟨C', hC', hD⟩ := hP P hPP ⟨hPP ▸ hok0, hRok.2.1, hRok.2.2⟩
  refine ⟨C', hC', fun Dr hDr => ?_⟩
  obtain ⟨c0', hc0'⟩ := hD Dr hDr
  refine ⟨max c0' cv, fun c hc d hd => ?_⟩
  have hc1 : 1 ≤ c := hcv.trans ((le_max_right _ _).trans hc)
  have hv := hvir c ((le_max_right _ _).trans hc)
  have hW := hv.2.2.1 P hPP d
  have hch : UpperE1.chiTildeOf OuterStrip.virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c =
      chiTilde P.toCutoffParams c := UpperE6.chiTildeOf_virasoro_fun P.toCutoffParams (c := c) (by linarith only [hc1])
  have h := hc0' c ((le_max_left _ _).trans hc) d hd
  unfold E8cellMidNearOf at h
  unfold E8cellMidNear
  rw [hch, hW] at h
  exact h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNear.e8cellMidNear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cellMidNear

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNear.e8cellMidNearOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cellMidNearOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNear
