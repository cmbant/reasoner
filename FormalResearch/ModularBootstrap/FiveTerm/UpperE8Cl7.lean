module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl7B
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl6
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8I
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidPoint
public import FormalResearch.Special.AirySiteCurve

/-!
# FIVE-U package E8, part 31: the tail clause `E8 (v)` (`cts:Wtip-tail`)

`e8cl7 : UniformEstBuf E8Cl7`: integrability and
`|∫_{σ_s}^∞ κ Re W(-κ s) ds - ((π√κ)^{-1} σ_s^{-1/2} + |a_1|/(3πκ^{3/2}) σ_s^{-3/2} + ∑_{N<n≤2N} Π_n(0))| ≤ C c^{-4/3} log c`.

Assembled from `cl7_analytic` (with the envelope `E8 (i)` and the local quadrature `E8 (iv)` as black boxes, merged into the
uniform shell by `UniformEstBuf.bind`), `cl7_sums`, the site data (`site_data`, `sites_unif`), the tail bounds `pi0_div_sum`,
`pi0_tail_sum`, and `κ σ̂(x_split) = |a_N|` (`mid_point`, `airySite_nodes`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Comb

/-- Using a `UniformEstBuf` estimate `S` as a hypothesis of another one: the second estimate may depend on the constants
`(C, C')` of the first (chosen at the same stages), and is stated with the second constant `0`. -/
theorem UniformEstBuf.bind {S T : ℝ → ℝ → ℝ → UpperParams → ℝ → ℝ → Prop} (h : UniformEstBuf S)
    (hT : ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r₂ → ∃ R : ParamRange, 0 < R.ν0max ∧
      ∀ P₀ : CutoffParams, R.ok0 P₀ → ∀ C₁ : ℝ, 1 ≤ C₁ → ∃ C : ℝ, 1 ≤ C ∧
        ∀ P : UpperParams, P.toCutoffParams = P₀ → R.ok P → ∀ C₁' : ℝ, 0 ≤ C₁' →
          ∀ D : ℝ, 0 < D → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → ∀ d : ℝ,
            |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c → S rs C₁ C₁' P c d → T rs C 0 P c d) :
    UniformEstBuf T := by
  obtain ⟨r₁, hr₁, h₁⟩ := h
  obtain ⟨r₂, hr₂, h₂⟩ := hT
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun rs hrs hsr => ?_⟩
  obtain ⟨R₁, hR₁, h₁⟩ := h₁ rs hrs (hsr.trans (min_le_left _ _))
  obtain ⟨R₂, hR₂, h₂⟩ := h₂ rs hrs (hsr.trans (min_le_right _ _))
  let R : ParamRange :=
    ⟨min R₁.ν0max R₂.ν0max, fun ν => max (R₁.Kmin ν) (R₂.Kmin ν),
      max R₁.CIlin R₂.CIlin, max R₁.n0min R₂.n0min⟩
  refine ⟨R, lt_min hR₁ hR₂, fun P₀ hP₀ => ?_⟩
  have hP₁ : R₁.ok0 P₀ := ⟨hP₀.1.trans (min_le_left _ _), (le_max_left _ _).trans hP₀.2⟩
  have hP₂ : R₂.ok0 P₀ := ⟨hP₀.1.trans (min_le_right _ _), (le_max_right _ _).trans hP₀.2⟩
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ P₀ hP₁
  obtain ⟨C, hC, h₂⟩ := h₂ P₀ hP₂ C₁ hC₁
  refine ⟨C, hC, fun P hP hPR => ?_⟩
  have hPR₁ : R₁.ok P :=
    ⟨hP ▸ hP₁, (add_le_add le_rfl (le_max_left _ _)).trans hPR.2.1, (le_max_left _ _).trans hPR.2.2⟩
  have hPR₂ : R₂.ok P :=
    ⟨hP ▸ hP₂, (add_le_add le_rfl (le_max_right _ _)).trans hPR.2.1, (le_max_right _ _).trans hPR.2.2⟩
  obtain ⟨C₁', hC₁', h₁⟩ := h₁ P hP hPR₁
  refine ⟨0, le_rfl, fun D hD => ?_⟩
  obtain ⟨c₁, h₁⟩ := h₁ D hD
  obtain ⟨c₂, h₂⟩ := h₂ P hP hPR₂ C₁' hC₁' D hD
  exact ⟨max c₁ c₂, fun c hc d hd =>
    h₂ c ((le_max_right _ _).trans hc) d hd (h₁ c ((le_max_left _ _).trans hc) d hd)⟩

/-- `κ σ̂^{(D)}(x_split^{(D)}) = |a_N|` over `D : OuterTipDatum`. -/
lemma kappa_sigma_splitOf (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → 2 ≤ Nsplit P0 c →
      kappaComb * sigmaHatOf D P0 c (xsplitOf D P0 c) = |airyZero (Nsplit P0 c)| := by
  obtain ⟨c1, hc1, h⟩ := mid_pointOf D P0 hν
  refine ⟨c1, hc1, fun c hc hN => ?_⟩
  obtain ⟨-, htau, -⟩ := h c hc (Nsplit P0 c) hN le_rfl
  have hc0 : 0 < c := by linarith
  have hlam : 0 < lam c := lam_pos' hc0
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hnode : airySite (Nsplit P0 c) = |airyZero (Nsplit P0 c)| / kappaComb := airySite_nodes (by omega)
  have : sigmaHatOf D P0 c (xsplitOf D P0 c) = airySite (Nsplit P0 c) := by
    unfold sigmaHatOf xsplitOf
    rw [htau]; field_simp
  rw [this, hnode]; field_simp

/-- `κ σ̂(x_split) = |a_N|`: the split point is the node of the Airy site curve at `N` (`θ = 1` there). -/
lemma kappa_sigma_split (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → 2 ≤ Nsplit P0 c →
      kappaComb * sigmaHat P0 c (xsplit P0 c) = |airyZero (Nsplit P0 c)| := by
  obtain ⟨c1, hc1, h⟩ := mid_point P0 hν
  refine ⟨c1, hc1, fun c hc hN => ?_⟩
  obtain ⟨-, htau, -⟩ := h c hc (Nsplit P0 c) hN le_rfl
  have hc0 : 0 < c := by linarith
  have hlam : 0 < lam c := lam_pos' hc0
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hnode : airySite (Nsplit P0 c) = |airyZero (Nsplit P0 c)| / kappaComb := airySite_nodes (by omega)
  have : sigmaHat P0 c (xsplit P0 c) = airySite (Nsplit P0 c) := by
    unfold sigmaHat xsplit
    rw [htau]; field_simp
  rw [this, hnode]; field_simp

/-- `N ≥ ν_0 c / 2` gives `N^{-4/3} ≤ (ν_0/2)^{-4/3} c^{-4/3}`. -/
lemma N_rpow_le {ν c : ℝ} {N : ℕ} (hν : 0 < ν) (hc : 0 < c) (hN : ν * c / 2 ≤ N) :
    (N : ℝ) ^ (-(4 / 3) : ℝ) ≤ (ν / 2) ^ (-(4 / 3) : ℝ) * c ^ (-(4 / 3) : ℝ) := by
  rw [← Real.mul_rpow (by positivity) hc.le, show ν / 2 * c = ν * c / 2 by ring]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hN (by norm_num)

/-- **`E8 (v)` over `D : UpperDatum`**: the tail beyond `σ_split^{(D)}`. -/
theorem e8cl7Of (D : OuterStrip.UpperDatum) : UniformEstBuf (E8Cl7Of D) := by
  refine UniformEstBuf.bind (UniformEstBuf.and (e8cl6Of D) (e8cl1Of D) (E8Cl6Of_mono D) (E8Cl1Of_mono D)) ?_
  obtain ⟨r0, hr0, hS⟩ := site_dataOf D
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨{ R with ν0max := min R.ν0max (kTip / 10) }, lt_min hR (by positivity), fun P0 hP0 C₁ hC₁ => ?_⟩
  have hok0 : R.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  have hν0 := P0.ν0_pos
  obtain ⟨Cs, hCs, hP⟩ := hRP P0 hok0
  obtain ⟨C0, hC0, hZ⟩ := deltaWKB_le_exists
  obtain ⟨B0, hB0, hcore⟩ := cl7_analyticOf D
  obtain ⟨cm, hcm1, hcm⟩ := kappa_sigma_splitOf D.toOuterTipDatum P0 hν
  have hCs0 : 0 ≤ Cs := by linarith
  have hKr0 : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * (P0.ν0 / kTip) ^ (2 / 3 : ℝ) := by positivity
  set Kr : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * (P0.ν0 / kTip) ^ (2 / 3 : ℝ) with hKr
  set C_H : ℝ := (Cs * Kr + C0) + (Cs * Kr + 1) with hCH
  have hCH0 : 0 < C_H := by have := mul_nonneg hCs0 hKr0; positivity
  obtain ⟨CT, hCT, hTT⟩ := airyProdTailExcept_le_unif 1 hCH0
  set Z0 : ℝ := ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) with hZ0def
  have hZ00 : 0 ≤ Z0 := tsum_nonneg fun m => by positivity
  set K1 : ℝ := CT * (Cs ^ 2 + Cs) * (10 / 9) ^ 2 * Z0 with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set A : ℝ := CT * C0 ^ 2 * (10 / 9) with hA
  have hA0 : 0 ≤ A := by positivity
  set K2 : ℝ := 2 * A * P0.ν0 ^ (-(7 / 3) : ℝ) with hK2
  have hK20 : 0 ≤ K2 := by positivity
  set Kn : ℝ := (P0.ν0 / 2) ^ (-(4 / 3) : ℝ) with hKn
  have hKn0 : 0 ≤ Kn := by positivity
  have hCfin : 1 ≤ 1 + 2 * C₁ * Kn + B0 * (1 + C₁) * Kn + K2 := by
    have a1 : 0 ≤ C₁ * Kn := mul_nonneg (by linarith) hKn0
    have a2 : 0 ≤ B0 * (1 + C₁) * Kn := mul_nonneg (mul_nonneg hB0 (by linarith)) hKn0
    linarith only [a1, a2, hK20]
  refine ⟨1 + 2 * C₁ * Kn + B0 * (1 + C₁) * Kn + K2, hCfin, fun P hPP hRok C₁' hC₁' Dv hD => ?_⟩
  obtain ⟨c0', hP1c⟩ := hP P hPP ⟨⟨hRok.1.1.trans (min_le_left _ _), hRok.1.2⟩, hRok.2.1, hRok.2.2⟩ Dv hD
  obtain ⟨cl, hcl1, hcl⟩ := lam_le_of_large (ε := 1) one_pos
  obtain ⟨cl2, hcl21, hcl2⟩ := lam_le_of_large (ε := 1 / (1 + K1 * Dv)) (by positivity)
  subst hPP
  refine ⟨max (max (max c0' cl) (max cl2 cm)) (max (max 3 (2 * P.ν0)) (34 / P.ν0)), fun c hc d hd ⟨h6, h1⟩ => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcc0, hcl'⟩, hcl2', hcm'⟩, ⟨hc3, hc2ν⟩, hcν⟩ := hc
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hν34 : 34 ≤ P.ν0 * c := by
    have := (div_le_iff₀ hν0).mp hcν
    linarith only [this]
  have hNfl : (P.ν0 * c) - 1 < (Nsplit P.toCutoffParams c : ℝ) := by
    have h := Nat.lt_floor_add_one (P.ν0 * c)
    have e : (Nsplit P.toCutoffParams c : ℝ) = (⌊P.ν0 * c⌋₊ : ℝ) := rfl
    linarith only [h, e]
  have hN32 : 32 ≤ Nsplit P.toCutoffParams c := by
    have : (32 : ℝ) < (Nsplit P.toCutoffParams c : ℝ) := by linarith only [hNfl, hν34]
    exact_mod_cast this.le
  have hN1 : 1 ≤ Nsplit P.toCutoffParams c := by omega
  have hNle : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hNhalf : P.ν0 * c / 2 ≤ (Nsplit P.toCutoffParams c : ℝ) := by linarith only [hNfl, hν34]
  have hlam0 := lam_pos' hc0
  have hlam1 : lam c ≤ 1 := hcl c hcl'
  obtain ⟨hδ, hε⟩ := hP1c c hcc0 d hd
  have hsu := sites_unifOf D P hc0 hCs0 hC0.le (fun k hk => hZ k hk) hδ hε
  have hT : ∀ n : ℕ, 2 ≤ n → ∀ T : ℝ,
      airyProdTailExcept 1 n (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c)
        (airyZero n : ℂ) = (T : ℂ) → T ≤ CT := fun n hn T hT' =>
    hTT (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c) hsu n (by omega) T hT'
  obtain ⟨-, -, hsqg, -⟩ := vac_decompOf D P c d hN1
  have hS : ∑' m : ℕ, Pi0Of D P c (m + 2) / (airyZero 1 - airyZero (m + 2)) ≤ K1 * lam c :=
    pi0_div_sumOf D P hCs0 hCT.le hlam0.le hlam1 hδ hε hT hsqg
  have hTl := pi0_tail_sumOf D P hCT.le (fun k hk => hZ k hk) hT hN1
  have h2N : P.ν0 * c ≤ ((2 * Nsplit P.toCutoffParams c : ℕ) : ℝ) := by
    push_cast; linarith only [hNfl, hν34]
  have hpow : ((2 * Nsplit P.toCutoffParams c : ℕ) : ℝ) ^ (-(7 / 3) : ℝ) ≤
      P.ν0 ^ (-(7 / 3) : ℝ) * c ^ (-(7 / 3) : ℝ) := by
    rw [← Real.mul_rpow hν0.le hc0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h2N (by norm_num)
  have hT2 : ∑' m : ℕ, Pi0Of D P c (2 * Nsplit P.toCutoffParams c + 1 + m) ≤ K2 * c ^ (-(7 / 3) : ℝ) := by
    refine hTl.trans ?_
    calc 2 * A * ((2 * Nsplit P.toCutoffParams c : ℕ) : ℝ) ^ (-(7 / 3) : ℝ)
        ≤ 2 * A * (P.ν0 ^ (-(7 / 3) : ℝ) * c ^ (-(7 / 3) : ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = K2 * c ^ (-(7 / 3) : ℝ) := by rw [hK2]; ring
  have hsums := cl7_sumsOf D P c d hN1 hS hT2
  have hσ := hcm c hcm' (by omega)
  obtain ⟨hJi, hJ⟩ := hcore P c d rs C₁ C₁ C₁' (by linarith) hN32 hσ h1 h6
  dsimp only [E8Cl7Of]
  refine ⟨hJi, ?_⟩
  set Z := (Nsplit P.toCutoffParams c : ℝ) ^ (-(4 / 3) : ℝ) with hZdef
  have hZ0 : 0 ≤ Z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hZle : Z ≤ Kn * c ^ (-(4 / 3) : ℝ) := N_rpow_le hν0 hc0 hNhalf
  have hlogc : 1 ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc0]
    have := Real.exp_one_lt_d9
    linarith
  have hlog2 : Real.log (2 * (Nsplit P.toCutoffParams c : ℝ)) ≤ 2 * Real.log c := by
    have h2 : 2 * (Nsplit P.toCutoffParams c : ℝ) ≤ c ^ 2 := by nlinarith only [hNle, hc2ν, hc0]
    calc Real.log (2 * (Nsplit P.toCutoffParams c : ℝ)) ≤ Real.log (c ^ 2) :=
          Real.log_le_log (by have : (32 : ℝ) ≤ Nsplit P.toCutoffParams c := by exact_mod_cast hN32
                              linarith) h2
      _ = 2 * Real.log c := by rw [Real.log_pow]; norm_num
  have hlogN : 0 ≤ Real.log (2 * (Nsplit P.toCutoffParams c : ℝ)) :=
    Real.log_nonneg (by have : (32 : ℝ) ≤ Nsplit P.toCutoffParams c := by exact_mod_cast hN32
                        linarith)
  have hcp : 0 ≤ c ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  set u : ℝ := c ^ (-(4 / 3) : ℝ) * Real.log c with hu
  have hu0 : 0 ≤ u := mul_nonneg hcp (by linarith)
  have hcu : c ^ (-(4 / 3) : ℝ) ≤ u := by
    rw [hu]; nlinarith only [hcp, hlogc]
  have hc73 : c ^ (-(7 / 3) : ℝ) ≤ c ^ (-(4 / 3) : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hc73' : 0 ≤ c ^ (-(7 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  have hdu : |d| * (K1 * lam c) ≤ u := by
    have hd' : |d| ≤ Dv * u := by rw [hu]; linarith only [hd]
    have hl : K1 * Dv * lam c ≤ 1 := by
      have h := hcl2 c hcl2'
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith only [h, mul_nonneg hK10 hD.le, mul_nonneg (mul_nonneg hK10 hD.le) hlam0.le]
    calc |d| * (K1 * lam c) ≤ (Dv * u) * (K1 * lam c) :=
          mul_le_mul_of_nonneg_right hd' (by positivity)
      _ = u * (K1 * Dv * lam c) := by ring
      _ ≤ u * 1 := mul_le_mul_of_nonneg_left hl hu0
      _ = u := mul_one _
  have hlogZ : C₁ * Z * Real.log (2 * (Nsplit P.toCutoffParams c : ℝ)) ≤ 2 * C₁ * Kn * u := by
    have h1' : C₁ * Z ≤ C₁ * (Kn * c ^ (-(4 / 3) : ℝ)) := mul_le_mul_of_nonneg_left hZle (by linarith)
    calc C₁ * Z * Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))
        ≤ C₁ * (Kn * c ^ (-(4 / 3) : ℝ)) * (2 * Real.log c) :=
          mul_le_mul h1' hlog2 hlogN (by have := mul_nonneg (by linarith : 0 ≤ C₁) (mul_nonneg hKn0 hcp); linarith)
      _ = 2 * C₁ * Kn * u := by rw [hu]; ring
  have hB : B0 * (1 + C₁) * Z ≤ B0 * (1 + C₁) * Kn * u := by
    have hb0 : 0 ≤ B0 * (1 + C₁) := mul_nonneg hB0 (by linarith)
    calc B0 * (1 + C₁) * Z ≤ B0 * (1 + C₁) * (Kn * c ^ (-(4 / 3) : ℝ)) := mul_le_mul_of_nonneg_left hZle hb0
      _ ≤ B0 * (1 + C₁) * (Kn * u) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcu hKn0) hb0
      _ = _ := by ring
  have hK2u : K2 * c ^ (-(7 / 3) : ℝ) ≤ K2 * u :=
    mul_le_mul_of_nonneg_left (hc73.trans hcu) hK20
  have key : ∀ (E1 E2 J G T Sg : ℝ), |J - (G + T)| ≤ E1 → |T - Sg| ≤ E2 → |J - (G + Sg)| ≤ E1 + E2 :=
    fun E1 E2 J G T Sg h1 h2 => by
      have := abs_add_le (J - (G + T)) (T - Sg)
      rw [show J - (G + T) + (T - Sg) = J - (G + Sg) by ring] at this
      linarith
  refine (key _ _ _ _ _ _ hJ hsums).trans ?_
  calc _ ≤ (2 * C₁ * Kn * u + B0 * (1 + C₁) * Kn * u) + (u + K2 * u) := by
        linarith only [hlogZ, hB, hdu, hK2u]
    _ = (1 + 2 * C₁ * Kn + B0 * (1 + C₁) * Kn + K2) * c ^ (-(4 / 3) : ℝ) * Real.log c := by rw [hu]; ring

/-- Virasoro specialisation of `e8cl7Of`. -/
theorem e8cl7_of_virasoro (h : UniformEstBuf (E8Cl7Of OuterStrip.virasoroUpperDatum)) : UniformEstBuf E8Cl7 := by
  obtain ⟨r0, hr0, hS⟩ := h
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨{ R with ν0max := min R.ν0max (kTip / 10) }, lt_min hR (by positivity), fun P0 hP0 => ?_⟩
  have hok0 : R.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hRP P0 hok0
  obtain ⟨cv, -, hvir⟩ := wtipOf_virasoro_eventually P0 hν
  refine ⟨C, hC, fun P hPP hRok => ?_⟩
  obtain ⟨C', hC', hD⟩ := hP P hPP ⟨hPP ▸ hok0, hRok.2.1, hRok.2.2⟩
  refine ⟨C', hC', fun Dv hDv => ?_⟩
  obtain ⟨c0', hP1c⟩ := hD Dv hDv
  refine ⟨max c0' cv, fun c hc d hd => ?_⟩
  have h1 := hP1c c ((le_max_left _ _).trans hc) d hd
  obtain ⟨-, -, hW, hPi, -, hσ⟩ := hvir c ((le_max_right _ _).trans hc)
  subst hPP
  dsimp only [E8Cl7Of, E8Cl7] at h1 ⊢
  rw [hσ] at h1
  simpa only [hW P rfl d, hPi P rfl] using h1

/-- **`E8 (v)`: the tail beyond `σ_split`.** -/
theorem e8cl7 : UniformEstBuf E8Cl7 := e8cl7_of_virasoro (e8cl7Of OuterStrip.virasoroUpperDatum)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8cl7Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cl7Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8cl7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cl7

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
