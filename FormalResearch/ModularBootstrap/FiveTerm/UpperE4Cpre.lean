module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperPsiTilde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCpreGlobalFree
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandClause
public import FormalResearch.ModularBootstrap.FiveTerm.UpperXsplitNear
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCombData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4BC
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Band
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Comb

/-!
# `E4`: every clause except the `Ẽ` bounds, from `E0`, `E1`, `E2` (`cts:regI-vdC`)

`upperE4_cpre` assembles, over the `UniformEst` shell, the clauses of `E4` that concern `C_pre`: a function `C_pre ∈ C¹(ℝ)` with
`0 < C_pre`, `|C_pre'| ≤ C` on `[ξ_* - r_*, x_split]`, the `B0ev` closeness for `x ≥ ξ_*` and the band clause for `x ≥ χ'_1(d)`.
It also exports the data `(F, ψ̃)` of the explicit amplitude (`ampB`) for which `C_pre = cpreExp` near every point of the interval,
so that the `Ẽ` clauses and `B_1` (which are built from the same amplitude) can be attached.  Inputs: `E0 (ii), (iii)` (the phase,
`psiTilde_of_E0`), `E1` (`x_split` near the tip, the first site), `E2` (the comb remainder, `upperCfu_comb_data`).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- The smallness conditions of `upperCpre_global_free` (with `k = c`, `M = C_M λ`) hold for large `c`. -/
lemma eventually_cpre_small (P : CutoffParams) {δ₀ : ℝ} (Cg CM : ℝ) (hδ₀ : 0 < δ₀) :
    ∀ᶠ c : ℝ in atTop, 1 < c ∧ 0 < delta P c ∧ delta P c < δ₀ ∧
      Cg * (delta P c + 1 / c + (CM * lam c) ^ 2 + 1 / c) ≤ 1 / 2 ∧ CM * lam c ≤ 1 / 2 := by
  have hd := tendsto_delta_zero P
  have hc : Tendsto (fun c : ℝ => 1 / c) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hl : Tendsto (fun c : ℝ => CM * lam c) atTop (𝓝 0) := by
    simpa using (tendsto_lambdaComb_atTop.const_mul CM)
  have h1 : Tendsto (fun c : ℝ => Cg * (delta P c + 1 / c + (CM * lam c) ^ 2 + 1 / c)) atTop (𝓝 0) := by
    have := (((hd.add hc).add (hl.pow 2)).add hc).const_mul Cg
    simpa using this
  filter_upwards [eventually_gt_atTop (1 : ℝ), hd.eventually (Iio_mem_nhds hδ₀),
    h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    hl.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with c hc1 hδ h3 h4
  exact ⟨hc1, mul_pos (mul_pos P.Kδ_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hc1) _)) (Real.log_pos hc1), hδ, h3, h4⟩

/-- `λ² ≤ k_tip^{-4/3} / c` for `c ≥ 1`. -/
lemma lam_sq_le {c : ℝ} (hc : 1 ≤ c) : lam c ^ 2 ≤ (kTip ^ (-(2 / 3) : ℝ)) ^ 2 * c⁻¹ := by
  obtain ⟨hz0, hz1, hz6, -, hlam, -⟩ := z_facts hc
  set z : ℝ := c ^ (-(1 / 6) : ℝ) with hz
  rw [hlam, mul_pow, ← pow_mul, ← hz6]
  have hk : 0 ≤ (kTip ^ (-(2 / 3) : ℝ)) ^ 2 := sq_nonneg _
  have : z ^ (4 * 2) ≤ z ^ 6 := pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
  exact mul_le_mul_of_nonneg_left this hk

/-- A ball around `i/2` of radius `1/32` lies in the band `|Im b - 1/2| ≤ 1/16`. -/
lemma ball_sub_band {b : ℂ} (hb : b ∈ ball (Complex.I / 2) (1 / 32)) : |b.im - 1 / 2| ≤ 1 / 16 := by
  rw [mem_ball_iff_norm] at hb
  have h := Complex.abs_im_le_norm (b - Complex.I / 2)
  have e : (b - Complex.I / 2).im = b.im - 1 / 2 := by simp
  rw [e] at h
  linarith

/-- An inequality `|X| ≤ C₁ Y` upgrades to `|X| ≤ C₂ Y` for `C₁ ≤ C₂` (`Y ≥ 0` follows). -/
lemma abs_le_mul_mono {X Y C₁ C₂ : ℝ} (h1 : 0 < C₁) (h2 : C₁ ≤ C₂) (h : |X| ≤ C₁ * Y) : |X| ≤ C₂ * Y := by
  have hY : 0 ≤ Y := by
    by_contra hcon
    push Not at hcon
    nlinarith only [h, abs_nonneg X, h1, hcon]
  exact h.trans (mul_le_mul_of_nonneg_right h2 hY)

/-- The same with the factor `Y = A B` split. -/
lemma abs_le_mul_mono' {X A B C₁ C₂ : ℝ} (h1 : 0 < C₁) (h2 : C₁ ≤ C₂) (h : |X| ≤ C₁ * A * B) :
    |X| ≤ C₂ * A * B := by
  rw [mul_assoc] at h ⊢
  exact abs_le_mul_mono h1 h2 h

/-- The data of the explicit amplitude: a comb remainder `F` (`‖F‖ ≤ M` near `i/2`, Hermitian, `F(i/2) = 0`, purely imaginary on the
edge) and a holomorphic phase `ψt` on `ball 0 r`, bounded by `Ψ`, equal to `ψ^up_δ` on `-α < a < 0` and real at `0`. -/
def AmpData (M δ r Ψ α : ℝ) (F ψt : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) ∧ (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) ∧
  (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) ∧
  F (Complex.I / 2) = 0 ∧ (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) ∧
  DifferentiableOn ℂ ψt (ball (0 : ℂ) r) ∧ (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) ∧
  (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUp δ a : ℝ) : ℂ)) ∧ ∃ ψ₀ : ℝ, ψt 0 = (ψ₀ : ℂ)

/-- **`E4`, the `C_pre` part** (every clause of `E4` except the `Ẽ` bounds and `B_1`): over the `UniformEst` shell, from `E0`, `E1`, `E2`
there are `r, Ψ, α > 0` and, for every admissible `(r_*, P, c, d)`, a `C¹` function `C_pre`, amplitude data `(F, ψt)` with
`‖F‖ ≤ C λ`, `C_pre = cpreExp δ c c F ψt` near every `x ∈ [ξ_* - r_*, x_split]`, and on that interval `0 < C_pre`, `|C_pre'| ≤ C`, the
`B0ev` closeness for `x ≥ ξ_*` and the band clause for `x ≥ χ'_1(d)` (all in the exact form of `E4`).  Class: proved from `E0, E1, E2`.

For the `Ẽ` assembly it also exports, for the **same** `F` (the comb remainder `Φ̃` of `E2`, so there is no identification problem): holomorphy on
`bandUpper (1/8)`, `|F| ≤ C λ` on `|Im b - 1/2| < 1/16`, the factorisation `B_D = -exp(c'Φ_0 + ΔΦ_δ - (3/2)φ_{ξ_*} + F)` on the band, and the
conjugated Hankel representation of `-ĥ_0 e^{c' L}` with `k = 4π c' x/3` (`upperCfu_hankel_of_edgeHyp`, `SD_H` from the `E1` pair-width
clause).  The window `[ξ_* - r_*, x_split]` lies in `|x - ξ_*| < ρ` for any prescribed `ρ > 0` (the constants `r, Ψ, α` are independent of `ρ`). -/
theorem upperE4_cpre (h0 : E0) (h1 : E1) (h2 : E2) :
    ∃ r Ψ α : ℝ, 0 < r ∧ 0 ≤ Ψ ∧ 0 < α ∧ ∀ ρ : ℝ, 0 < ρ → UniformEst fun rs C P c d =>
      let P0 := P.toCutoffParams
      let δ := delta P0 c
      1 < c ∧ 0 < δ ∧ δ < 1 / 10 ∧
      ∃ (Cpre : ℝ → ℝ) (F ψt : ℂ → ℂ), ContDiff ℝ 1 Cpre ∧ AmpData (C * lam c) δ r Ψ α F ψt ∧
        DifferentiableOn ℂ F (bandUpper (1 / 8)) ∧
        (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ C * lam c) ∧
        (∀ b ∈ bandUpper (1 / 8), BD P c d b = -Complex.exp
          ((c : ℂ) * Phi0 b + DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b)) ∧
        (∀ x : ℝ, 0 < x → ((-hhatProf P c d x * Real.exp (c * Lfun x) : ℝ) : ℂ) =
          (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
            ∫ u : ℝ, starRingEnd ℂ (upperAmp δ F (4 * π * c * x / 3) ((u : ℂ) + Complex.I / 2)) *
              Complex.exp (Complex.I * ((c * phiDual u x : ℝ) : ℂ))) ∧
        ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P0 c →
          |x - xiStar| < ρ ∧
          Cpre =ᶠ[𝓝 x] cpreExp δ c c F ψt ∧ 0 < Cpre x ∧ |deriv Cpre x| ≤ C ∧
          (xiStar ≤ x →
            |Cpre x - 2 * Real.sqrt (2 / (3 * x)) * (B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
              C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * x)) * |(B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|)) ∧
          (chi1 P0 c d ≤ x →
            |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
                  (kappaComb * sigmaHat P0 c x) ^ (-(1 / 2) : ℝ)) - combAmp δ x * Rdel δ x| ≤
                C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHat P0 c x)⁻¹) * (combAmp δ x * Rdel δ x)) := by
  obtain ⟨K, Ψ', α, rE, hK, hΨ', hα, hrE, hαrE, hpsi⟩ := psiTilde_of_E0 h0
  obtain ⟨-, τ0, CE, hτ0, hCE, hE0⟩ := h0
  obtain ⟨r₀g, hr₀g, hglob⟩ := upperCpre_global_free
  obtain ⟨r₀b, hr₀b, hbandr⟩ := upperCpre_band_chi1
  set r : ℝ := min (min r₀g r₀b) rE with hrdef
  have hr0 : 0 < r := lt_min (lt_min hr₀g hr₀b) hrE
  have hrg : r ≤ r₀g := (min_le_left _ _).trans (min_le_left _ _)
  have hrb : r ≤ r₀b := (min_le_left _ _).trans (min_le_right _ _)
  have hrrE : r ≤ rE := min_le_right _ _
  obtain ⟨δ₀g, Cg, c₀g, rxg, C₀g, hδ₀g, hCg, hc₀g, hrxg, hC₀g, hglob'⟩ := hglob r hr0 hrg α Ψ' hα hΨ'
  obtain ⟨Ψ₀b, ρb, rxb, hΨ₀b, hρb, hrxb, hband⟩ := hbandr r hr0 hrb α hα
  set Ψ : ℝ := max Ψ₀b Ψ' with hΨdef
  have hΨ0 : 0 ≤ Ψ := le_max_of_le_right hΨ'
  obtain ⟨δH, CH, hδH, hδH10, hCH, hSDbase⟩ := h0Vir_edgeHankelHyp
  obtain ⟨r0c, hr0c, hcomb⟩ := upperCfu_comb_data h1 h2
  obtain ⟨r01, hr01, h1'⟩ := h1
  obtain ⟨C₀x, hC₀x, hxs⟩ := xsplit_lt_of_E1
  refine ⟨r, Ψ, α, hr0, hΨ0, hα, fun ρ hρ => ?_⟩
  set rx : ℝ := min (min rxg rxb) ρ with hrxdef
  have hrx : 0 < rx := lt_min (lt_min hrxg hrxb) hρ
  have hrx_g : rx ≤ rxg := (min_le_left _ _).trans (min_le_left _ _)
  have hrx_b : rx ≤ rxb := (min_le_left _ _).trans (min_le_right _ _)
  have hrx_ρ : rx ≤ ρ := min_le_right _ _
  refine ⟨min (min r0c r01) (rx / 2), lt_min (lt_min hr0c hr01) (by positivity), fun rs hrs hrsr => ?_⟩
  have hrs_c : rs ≤ r0c := hrsr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrs_1 : rs ≤ r01 := hrsr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrs_x : rs ≤ rx / 2 := hrsr.trans (min_le_right _ _)
  obtain ⟨Rc, hRc, hcP⟩ := hcomb rs hrs hrs_c
  obtain ⟨R1, hR1, h1P⟩ := h1' rs hrs hrs_1
  refine ⟨⟨min (min Rc.ν0max R1.ν0max) (rx ^ 2 / 24), fun ν => max (Rc.Kmin ν) (R1.Kmin ν),
    max Rc.CIlin R1.CIlin, max Rc.n0min R1.n0min⟩, lt_min (lt_min hRc hR1) (by positivity), fun P0 hP0 => ?_⟩
  have hP1 : R1.ok0 P0 :=
    ⟨hP0.1.trans ((min_le_left _ _).trans (min_le_right _ _)), (le_max_right _ _).trans hP0.2⟩
  have hPc : Rc.ok0 P0 :=
    ⟨hP0.1.trans ((min_le_left _ _).trans (min_le_left _ _)), (le_max_left _ _).trans hP0.2⟩
  have hν : P0.ν0 ≤ rx ^ 2 / 24 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C1, hC1, hE1P⟩ := h1P P0 hP1
  obtain ⟨Cc, hCc, hcombP⟩ := hcP P0 hPc
  -- the band constant, for `K_δ = P0.Kδ`
  obtain ⟨Cb, hCb, hbandD⟩ := hband P0.Kδ Cc CE Ψ P0.Kδ_pos (by linarith) hCE (le_max_left _ _)
  set kp : ℝ := kTip ^ (-(2 / 3) : ℝ) with hkp
  set Ccl : ℝ := Cg * (2 + Cc ^ 2 * kp ^ 2) with hCcl
  have hCcl0 : 0 < Ccl := by positivity
  set Cfin : ℝ := Ccl + C1 + Cc + C₀g * Real.exp (1 / 2 + Ψ' * r) + Cb with hCfin
  have hCfin1 : 1 ≤ Cfin := by
    have : 0 ≤ C₀g * Real.exp (1 / 2 + Ψ' * r) := by positivity
    linarith
  refine ⟨Cfin, hCfin1, fun P hPP hPR D hD => ?_⟩
  subst hPP
  have hPR1 : R1.ok P :=
    ⟨hP1, (add_le_add le_rfl (le_max_right _ _)).trans hPR.2.1, (le_max_right _ _).trans hPR.2.2⟩
  have hPRc : Rc.ok P :=
    ⟨hPc, (add_le_add le_rfl (le_max_left _ _)).trans hPR.2.1, (le_max_left _ _).trans hPR.2.2⟩
  obtain ⟨c₁, hc₁⟩ := hE1P P rfl hPR1 D hD
  obtain ⟨c₂, hc₂⟩ := hcombP P rfl hPRc D hD
  obtain ⟨c₃, hc₃⟩ := eventually_atTop.mp
    (eventually_cpre_small P.toCutoffParams Cg Cc (lt_min (lt_min hδ₀g (by norm_num : (0 : ℝ) < 1 / 4)) hδH))
  obtain ⟨c₄, hc₄1, hband'⟩ := hbandD D hD
  have h5 : Tendsto (fun c : ℝ => 2 * C1 * lam c) atTop (𝓝 0) := by
    simpa using tendsto_lambdaComb_atTop.const_mul (2 * C1)
  obtain ⟨c₅, hc₅⟩ := eventually_atTop.mp
    ((h5.eventually_le_const (by positivity : (0 : ℝ) < rx / 2)).and (eventually_ge_atTop c₀g))
  have hν0 := P.toCutoffParams.ν0_pos
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max c₅ (max (1 / P.toCutoffParams.ν0) (12 * C₀x / (π * rx ^ 2) + 1)))))),
    fun c hc d hd => ?_⟩
  have hcc₁ : c₁ ≤ c := (le_max_left _ _).trans hc
  have hcc₂ : c₂ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcc₃ : c₃ ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc
  have hcc₄ : c₄ ≤ c :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hc
  have hcc₅ : c₅ ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))))).trans hc
  have hcν : 1 / P.toCutoffParams.ν0 ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hc
  have hcx : 12 * C₀x / (π * rx ^ 2) + 1 ≤ c := ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hc
  obtain ⟨hA, -, -, -, hE, -, hG, hH, hw, -, -, -⟩ := hc₁ c hcc₁ d hd
  obtain ⟨hcpos, hδpos, hδlt, F, hFd, hF0, hBD, hFbd, hFre, hFh⟩ := hc₂ c hcc₂ d hd
  obtain ⟨hc1, -, hδg, hsmall, hM2⟩ := hc₃ c hcc₃
  obtain ⟨hlam1, hcg⟩ := hc₅ c hcc₅
  set P0 : CutoffParams := P.toCutoffParams with hP0def
  set δ : ℝ := delta P0 c with hδdef
  have hδ₀ : δ < δ₀g := hδg.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ4 : δ < 1 / 4 := hδg.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδH' : δ < δH := hδg.trans_le (min_le_right _ _)
  have hlam0 : 0 ≤ lam c := by
    unfold lam lambdaComb; exact Real.rpow_nonneg (by have := kTip_pos; positivity) _
  -- the window: `x_split` is close to the tip
  have hN1 : 1 ≤ Nsplit P0 c := by
    unfold Nsplit
    refine Nat.one_le_iff_ne_zero.mpr ?_
    intro h0'
    have := Nat.floor_eq_zero.mp h0'
    have h2' : 1 ≤ P0.ν0 * c := by
      have := (div_le_iff₀ hν0).mp hcν
      linarith
    linarith
  have hN1' : (1 : ℝ) ≤ (Nsplit P0 c : ℝ) := by exact_mod_cast hN1
  have hxs' : xsplit P0 c < xiStar + rx := by
    refine hxs P0 c rx C1 hrx (by linarith) hν hc1.le hN1 ?_ ?_ (hA _ hN1').1 (hE _ hN1' (by linarith)).1
    · have := hlam1; linarith
    · have h1' : 12 * C₀x / (π * rx ^ 2) < c := by linarith
      exact h1'
  -- the interval and the global `C¹` function
  set u : ℝ := xiStar - rs with hudef
  set v : ℝ := max u (xsplit P0 c) with hvdef
  have hrs_lt : rs < rx := by linarith
  have hu : xiStar - rxg < u := by
    linarith [hrx_g]
  have huv : u ≤ v := le_max_left _ _
  have hv : v < xiStar + rxg := by
    refine max_lt (by linarith [hrxg, hrs]) ?_
    exact hxs'.trans_le (by linarith [hrx_g])
  have hFd' : DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) := by
    refine hFd.mono fun b hb => ?_
    have := ball_sub_band hb
    show |b.im - 1 / 2| < 1 / 8
    linarith
  have hFb' : ∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ Cc * lam c := fun b hb => (hFbd b (ball_sub_band hb)).1
  have hFh' : ∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b) := by
    intro b hb
    have := ball_sub_band hb
    exact hFh b (by linarith)
  obtain ⟨ψt, hψd, hψb, hψneg, hψ0⟩ := hpsi δ hδpos hδ4
  have hψd' : DifferentiableOn ℂ ψt (ball (0 : ℂ) r) := hψd.mono (ball_subset_ball hrrE)
  have hψb' : ∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ := fun a ha =>
    (hψb a (ball_subset_ball hrrE ha)).trans (le_max_right _ _)
  have hψb'' : ∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ' := fun a ha => hψb a (ball_subset_ball hrrE ha)
  have hMle : Cc * lam c ≤ 1 / 2 := hM2
  obtain ⟨Cpre, hCpre, hEq, hprops⟩ := hglob' δ c c (Cc * lam c) F ψt hδpos hδ₀ hcpos hcg
    hMle (by simpa using hsmall) hFd' hFb' hFh' hF0 hFre hψd' hψb'' hψneg hψ0 u v hu huv hv
  have hexp0 : 0 ≤ C₀g * Real.exp (1 / 2 + Ψ' * r) := by positivity
  have hCc_le : Cc ≤ Cfin := by linarith
  have hCb_le : Cb ≤ Cfin := by linarith
  have hCd_le : C₀g * Real.exp (1 / 2 + Ψ' * r) ≤ Cfin := by linarith
  have hCcl_le : Ccl ≤ Cfin := by linarith
  have hwidth (k : ℕ) (hk : 2 ≤ k) : |epsPrime P c k| ≤ 1 / 8 := by
    obtain ⟨_, _, hnn, hle, _⟩ := hw k hk
    rwa [abs_of_nonneg hnn]
  have hSD := hSDbase P c d hcpos hδpos hδH' hwidth
  refine ⟨hc1, hδpos, hδlt, Cpre, F, ψt, hCpre, ⟨hFd', fun b hb => (hFb' b hb).trans (mul_le_mul_of_nonneg_right hCc_le hlam0), hFh', hF0,
    hFre, hψd', hψb', hψneg, hψ0⟩, hFd,
    fun b hb => (hFbd b hb.le).1.trans (mul_le_mul_of_nonneg_right (hCc_le.trans' le_rfl) hlam0), hBD,
    fun x hx => upperCfu_hankel_of_edgeHyp hcpos hx (by positivity) hδpos hδ4 hSD hBD, ?_⟩
  intro x hx1 hx2
  have hxI : x ∈ Icc u v := ⟨hx1, hx2.trans (le_max_right _ _)⟩
  have hxρ : |x - xiStar| < ρ := by
    rw [abs_lt]
    constructor
    · have : rs < rx := hrs_lt
      linarith [hrx_ρ]
    · have := hxs'
      linarith [hrx_ρ]
  obtain ⟨hpos, hder, hclose⟩ := hprops x hxI
  have hxpt : Cpre x = cpreExp δ c c F ψt x := (hEq x hxI).eq_of_nhds
  refine ⟨hxρ, hEq x hxI, hpos, hder.trans hCd_le, fun hxξ => ?_, fun hchi => ?_⟩
  · -- closeness
    have h := hclose hxξ
    have hl2 := lam_sq_le hc1.le
    have hw : 0 < c⁻¹ := inv_pos.mpr hcpos
    have hone : 1 / c = c⁻¹ := one_div c
    have hS : Cg * (δ + 1 / c + (Cc * lam c) ^ 2 + 1 / c) ≤ Cfin * (δ + c⁻¹) := by
      rw [hone, mul_pow]
      have h1 : Cc ^ 2 * lam c ^ 2 ≤ Cc ^ 2 * (kp ^ 2 * c⁻¹) := mul_le_mul_of_nonneg_left hl2 (sq_nonneg _)
      have h2 : Cg * (δ + c⁻¹ + Cc ^ 2 * lam c ^ 2 + c⁻¹) ≤ Cg * (δ + c⁻¹ + Cc ^ 2 * (kp ^ 2 * c⁻¹) + c⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1]) hCg.le
      have h3 : Cg * (δ + c⁻¹ + Cc ^ 2 * (kp ^ 2 * c⁻¹) + c⁻¹) ≤ Ccl * (δ + c⁻¹) := by
        rw [hCcl]
        have hq : 0 ≤ Cg * (Cc ^ 2 * kp ^ 2 + 1) * δ := by positivity
        nlinarith only [hq]
      have h4 : Ccl * (δ + c⁻¹) ≤ Cfin * (δ + c⁻¹) :=
        mul_le_mul_of_nonneg_right hCcl_le (by positivity)
      linarith only [h2, h3, h4]
    have hY : 0 ≤ 2 * Real.sqrt (2 / (3 * x)) * |(B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| := by positivity
    unfold cpreScale at h
    rw [mul_assoc] at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_right hS hY)
  · -- band
    have hxrb : x < xiStar + rxb := hx2.trans_lt (hxs'.trans_le (by linarith [hrx_b]))
    have hΨτ : ∀ τ : ℝ, 0 < τ → |psiDelta δ τ| ≤ CE := by
      intro τ hτ
      have h1 := ((hE0 δ hδpos hδ4).2 τ hτ).1
      have h2 : (1 + τ) ^ (-(1 / 2) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      calc |psiDelta δ τ| ≤ CE * (1 + τ) ^ (-(1 / 2) : ℝ) := h1
        _ ≤ CE * 1 := mul_le_mul_of_nonneg_left h2 hCE.le
        _ = CE := mul_one _
    have h := hband' P0 c d x (Cc * lam c) F ψt rfl hcc₄ hd le_rfl hFd' hFb' hFh' hFre hψd' hψb' hψneg hG hH hΨτ hchi hxrb
    rw [← hxpt] at h
    exact abs_le_mul_mono' hCb hCb_le h

/-- General-weight data of the explicit amplitude (`ctu:upper-transfer`, `cts:regI-vdC`). -/
def AmpDataOf (D : OuterStripDatum) (M δ r Ψ α : ℝ) (F ψt : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) ∧ (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) ∧
  (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) ∧
  F (Complex.I / 2) = 0 ∧ (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) ∧
  DifferentiableOn ℂ ψt (ball (0 : ℂ) r) ∧ (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) ∧
  (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUpOf D δ a : ℝ) : ℂ)) ∧ ∃ ψ₀ : ℝ, ψt 0 = (ψ₀ : ℂ)

/-- **General-weight `E4`, the `C_pre` part** (`ctu:upper-transfer`, `cts:regI-vdC`): assembles all non-`Ẽ`
clauses of `E4Of D` together with the comb remainder `F`, holomorphic phase `ψt`, and the order-`(w-1)` Hankel
representation of `-hhatProfOf D P c d x * exp(c * Lfun x)`. -/
theorem upperE4_cpreOf (D : UpperDatum) (h0 : UpperE0.E0Of D.toOuterTipDatum) (h0' : UpperE0.E0ii'Of D.toOuterTipDatum)
    (h1 : UpperE1.E1Of D) (h2 : UpperE2.E2Of D) :
    ∃ r Ψ α : ℝ, 0 < r ∧ 0 ≤ Ψ ∧ 0 < α ∧ ∀ ρ : ℝ, 0 < ρ → UniformEst fun rs C P c d =>
      let P0 := P.toCutoffParams
      let δ := delta P0 c
      1 < c ∧ 0 < δ ∧ δ < 1 / 10 ∧
      ∃ (Cpre : ℝ → ℝ) (F ψt : ℂ → ℂ), ContDiff ℝ 1 Cpre ∧ AmpDataOf D.toOuterStripDatum (C * lam c) δ r Ψ α F ψt ∧
        DifferentiableOn ℂ F (bandUpper (1 / 8)) ∧
        (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ C * lam c) ∧
        (∀ x : ℝ, 0 < x → ((-hhatProfOf D P c d x * Real.exp (c * Lfun x) : ℝ) : ℂ) =
          ((Real.sqrt (2 * c / (3 * x)) / x ^ (D.prob.w - 1) : ℝ) : ℂ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
            ∫ u : ℝ, starRingEnd ℂ (UpperE3.upperAmpOf D δ F (4 * π * c * x / 3) ((u : ℂ) + Complex.I / 2)) *
              Complex.exp (Complex.I * ((c * phiDual u x : ℝ) : ℂ))) ∧
        ∀ x : ℝ, xiStar - rs ≤ x → x ≤ UpperE1.xsplitOf D.toOuterTipDatum P0 c →
          |x - xiStar| < ρ ∧
          Cpre =ᶠ[𝓝 x] cpreExpOf D δ c c F ψt ∧ 0 < Cpre x ∧ |deriv Cpre x| ≤ C ∧
          (xiStar ≤ x →
            |Cpre x - 2 * Real.sqrt (2 / (3 * x)) * (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
              C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * x)) * |(D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|)) ∧
          (UpperE1.chi1Of D.toOuterTipDatum P0 c d ≤ x →
            |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
                  (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x) ^ (-(1 / 2) : ℝ)) -
                combAmpOf D.toOuterStripDatum δ x * Rdel δ x| ≤
              C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x)⁻¹) *
                (combAmpOf D.toOuterStripDatum δ x * Rdel δ x)) := by
  obtain ⟨K, Ψ', α, rE, hK, hΨ', hα, hrE, hαrE, hpsi⟩ := psiTildeOf_of_E0Of D.toOuterTipDatum h0
  obtain ⟨r₀g, k₀g, hr₀g, hk₀g, hglob⟩ := upperCpre_global_freeOf D h0 h0'
  obtain ⟨-, τ0, CE, hτ0, hCE, hE0⟩ := h0
  obtain ⟨r₀b, hr₀b, hbandr⟩ := upperCpre_band_chi1Of D
  set r : ℝ := min (min r₀g r₀b) rE with hrdef
  have hr0 : 0 < r := lt_min (lt_min hr₀g hr₀b) hrE
  have hrg : r ≤ r₀g := (min_le_left _ _).trans (min_le_left _ _)
  have hrb : r ≤ r₀b := (min_le_left _ _).trans (min_le_right _ _)
  have hrrE : r ≤ rE := min_le_right _ _
  obtain ⟨δ₀g, Cg, c₀g, rxg, C₀g, hδ₀g, hCg, hc₀g, hrxg, hC₀g, hglob'⟩ := hglob r hr0 hrg α Ψ' hα hΨ'
  obtain ⟨rxb, hrxb, hband⟩ := hbandr r hr0 hrb α hα
  set Ψ : ℝ := Ψ' with hΨdef
  have hΨ0 : 0 ≤ Ψ := hΨ'
  obtain ⟨r0c, hr0c, hcomb⟩ := UpperE3.e3_comb_repOf D h1 h2
  obtain ⟨r01, hr01, h1'⟩ := h1
  obtain ⟨C₀x, hC₀x, hxs⟩ := xsplit_lt_of_E1Of D.toOuterStripDatum
  refine ⟨r, Ψ, α, hr0, hΨ0, hα, fun ρ hρ => ?_⟩
  set rx : ℝ := min (min rxg rxb) ρ with hrxdef
  have hrx : 0 < rx := lt_min (lt_min hrxg hrxb) hρ
  have hrx_g : rx ≤ rxg := (min_le_left _ _).trans (min_le_left _ _)
  have hrx_b : rx ≤ rxb := (min_le_left _ _).trans (min_le_right _ _)
  have hrx_ρ : rx ≤ ρ := min_le_right _ _
  refine ⟨min (min r0c r01) (rx / 2), lt_min (lt_min hr0c hr01) (by positivity), fun rs hrs hrsr => ?_⟩
  have hrs_c : rs ≤ r0c := hrsr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrs_1 : rs ≤ r01 := hrsr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrs_x : rs ≤ rx / 2 := hrsr.trans (min_le_right _ _)
  obtain ⟨Rc, hRc, hcP⟩ := hcomb rs hrs hrs_c
  obtain ⟨R1, hR1, h1P⟩ := h1' rs hrs hrs_1
  refine ⟨⟨min (min Rc.ν0max R1.ν0max) (rx ^ 2 / 24), fun ν => max (Rc.Kmin ν) (R1.Kmin ν),
    max Rc.CIlin R1.CIlin, max Rc.n0min R1.n0min⟩, lt_min (lt_min hRc hR1) (by positivity), fun P0 hP0 => ?_⟩
  have hP1 : R1.ok0 P0 := ⟨hP0.1.trans ((min_le_left _ _).trans (min_le_right _ _)), (le_max_right _ _).trans hP0.2⟩
  have hPc : Rc.ok0 P0 := ⟨hP0.1.trans ((min_le_left _ _).trans (min_le_left _ _)), (le_max_left _ _).trans hP0.2⟩
  have hν : P0.ν0 ≤ rx ^ 2 / 24 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C1, hC1, hE1P⟩ := h1P P0 hP1
  obtain ⟨Cc, hCc, hcombP⟩ := hcP P0 hPc
  obtain ⟨Cb, hCb, hbandD⟩ := hband P0.Kδ Cc CE Ψ P0.Kδ_pos (by linarith) hCE hΨ0
  set kp : ℝ := kTip ^ (-(2 / 3) : ℝ) with hkp
  set Ccl : ℝ := Cg * (2 + Cc ^ 2 * kp ^ 2) with hCcl
  have hCcl0 : 0 < Ccl := by positivity
  set Cfin : ℝ := Ccl + C1 + Cc + C₀g * Real.exp (1 / 2 + Ψ' * r) + Cb with hCfin
  have hCfin1 : 1 ≤ Cfin := by
    have : 0 ≤ C₀g * Real.exp (1 / 2 + Ψ' * r) := by positivity
    linarith
  refine ⟨Cfin, hCfin1, fun P hPP hPR D_d hD => ?_⟩
  subst hPP
  have hPR1 : R1.ok P := ⟨hP1, (add_le_add le_rfl (le_max_right _ _)).trans hPR.2.1, (le_max_right _ _).trans hPR.2.2⟩
  have hPRc : Rc.ok P := ⟨hPc, (add_le_add le_rfl (le_max_left _ _)).trans hPR.2.1, (le_max_left _ _).trans hPR.2.2⟩
  obtain ⟨c₁, hc₁⟩ := hE1P P rfl hPR1 D_d hD
  obtain ⟨c₂, hc₂⟩ := hcombP P rfl hPRc D_d hD
  obtain ⟨c₃, hc₃⟩ := eventually_atTop.mp
    (eventually_cpre_small P.toCutoffParams Cg Cc (lt_min hδ₀g (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨c₄, hc₄1, hband'⟩ := hbandD D_d hD
  have h5 : Tendsto (fun c : ℝ => 2 * C1 * lam c) atTop (𝓝 0) := by
    simpa using tendsto_lambdaComb_atTop.const_mul (2 * C1)
  obtain ⟨c₅, hc₅⟩ := eventually_atTop.mp
    ((h5.eventually_le_const (by positivity : (0 : ℝ) < rx / 2)).and (eventually_ge_atTop (max c₀g k₀g)))
  have hν0 := P.toCutoffParams.ν0_pos
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max c₅ (max (1 / P.toCutoffParams.ν0) (12 * C₀x / (π * rx ^ 2) + 1)))))),
    fun c hc d hd => ?_⟩
  have hcc₁ : c₁ ≤ c := (le_max_left _ _).trans hc
  have hcc₂ : c₂ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcc₃ : c₃ ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc
  have hcc₄ : c₄ ≤ c :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hc
  have hcc₅ : c₅ ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))))).trans hc
  have hcν : 1 / P.toCutoffParams.ν0 ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hc
  have hcx : 12 * C₀x / (π * rx ^ 2) + 1 ≤ c := ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hc
  obtain ⟨hA, -, -, -, hE, -, hG, hH, -, -, -, -⟩ := hc₁ c hcc₁ d hd
  obtain ⟨hc1c, hδpos, hδlt, -, F, hFd, hFbd, hFh, hFre, hHank⟩ := hc₂ c hcc₂ d hd
  obtain ⟨hc1, -, hδg, hsmall, hM2⟩ := hc₃ c hcc₃
  obtain ⟨hlam1, hcgk⟩ := hc₅ c hcc₅
  have hcg : c₀g ≤ c := (le_max_left _ _).trans hcgk
  have hck : k₀g ≤ c := (le_max_right _ _).trans hcgk
  have hcpos : 0 < c := zero_lt_one.trans hc1
  set P0 : CutoffParams := P.toCutoffParams with hP0def
  set δ : ℝ := delta P0 c with hδdef
  have hδ₀ : δ < δ₀g := hδg.trans_le (min_le_left _ _)
  have hδ4 : δ < 1 / 4 := hδg.trans_le (min_le_right _ _)
  have hlam0 : 0 ≤ lam c := by unfold lam lambdaComb; exact Real.rpow_nonneg (by have := kTip_pos; positivity) _
  have hN1 : 1 ≤ Nsplit P0 c := by
    unfold Nsplit; refine Nat.one_le_iff_ne_zero.mpr fun h0' => ?_
    have := Nat.floor_eq_zero.mp h0'
    have h2' : 1 ≤ P0.ν0 * c := by have := (div_le_iff₀ hν0).mp hcν; linarith
    linarith
  have hN1' : (1 : ℝ) ≤ (Nsplit P0 c : ℝ) := by exact_mod_cast hN1
  have hxs' : UpperE1.xsplitOf D.toOuterTipDatum P0 c < xiStar + rx := by
    refine hxs P0 c rx C1 _ _ hrx (by linarith) hν hc1.le hN1 (by linarith) (by linarith)
      (hA _ hN1').1 (hE _ hN1' (by linarith)).1
  set u : ℝ := xiStar - rs with hudef
  set v : ℝ := max u (UpperE1.xsplitOf D.toOuterTipDatum P0 c) with hvdef
  have hrs_lt : rs < rx := by linarith
  have hu : xiStar - rxg < u := by linarith [hrx_g]
  have huv : u ≤ v := le_max_left _ _
  have hv : v < xiStar + rxg := max_lt (by linarith [hrxg, hrs]) (hxs'.trans_le (by linarith [hrx_g]))
  have hFd' : DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) := hFd.mono fun b hb => by
    have := ball_sub_band hb; show |b.im - 1 / 2| < 1 / 8; linarith
  have hFb' : ∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ Cc * lam c := fun b hb => (hFbd b (ball_sub_band hb)).1
  have hFh' : ∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b) := fun b hb =>
    hFh b (by have := ball_sub_band hb; linarith)
  have hF0 : F (Complex.I / 2) = 0 := by
    have hre0 : (F (Complex.I / 2)).re = 0 := by simpa using hFre 0
    have hconj0 : starRingEnd ℂ (F (Complex.I / 2)) = F (Complex.I / 2) := by
      have h1 := hFh (Complex.I / 2) (by norm_num)
      have h2 : -starRingEnd ℂ (Complex.I / 2) = Complex.I / 2 := by
        apply Complex.ext <;> simp [Complex.div_ofNat]
      rw [h2] at h1
      exact h1.symm
    have him0 : (F (Complex.I / 2)).im = 0 := Complex.conj_eq_iff_im.mp hconj0
    exact Complex.ext (by simpa using hre0) (by simpa using him0)
  obtain ⟨ψt, hψd, hψb, hψneg, hψ0⟩ := hpsi δ hδpos hδ4
  have hψd' : DifferentiableOn ℂ ψt (ball (0 : ℂ) r) := hψd.mono (ball_subset_ball hrrE)
  have hψb' : ∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ := fun a ha => hψb a (ball_subset_ball hrrE ha)
  have hM0 : 0 ≤ Cc * lam c := mul_nonneg (by linarith) hlam0
  obtain ⟨Cpre, hCpre, hEq, hprops⟩ := hglob' δ c c (Cc * lam c) F ψt hδpos hδ₀ hck hcg hM0 hM2
    (by simpa using hsmall) hFd' hFb' hFh' hF0 hFre hψd' hψb' hψneg hψ0 u v hu huv hv
  have hexp0 : 0 ≤ C₀g * Real.exp (1 / 2 + Ψ' * r) := by positivity
  have hCc_le : Cc ≤ Cfin := by linarith
  have hCb_le : Cb ≤ Cfin := by linarith
  have hCd_le : C₀g * Real.exp (1 / 2 + Ψ' * r) ≤ Cfin := by linarith
  have hCcl_le : Ccl ≤ Cfin := by linarith
  refine ⟨hc1, hδpos, hδlt, Cpre, F, ψt, hCpre,
    ⟨hFd', fun b hb => (hFb' b hb).trans (mul_le_mul_of_nonneg_right hCc_le hlam0), hFh', hF0, hFre, hψd', hψb', hψneg, hψ0⟩,
    hFd, fun b hb => (hFbd b hb.le).1.trans (mul_le_mul_of_nonneg_right hCc_le hlam0), hHank, ?_⟩
  intro x hx1 hx2
  have hxI : x ∈ Icc u v := ⟨hx1, hx2.trans (le_max_right _ _)⟩
  have hxρ : |x - xiStar| < ρ := by rw [abs_lt]; constructor <;> linarith [hrs_lt, hxs', hrx_ρ]
  obtain ⟨hpos, hder, hclose⟩ := hprops x hxI
  have hxpt : Cpre x = cpreExpOf D δ c c F ψt x := (hEq x hxI).eq_of_nhds
  refine ⟨hxρ, hEq x hxI, hpos, hder.trans hCd_le, fun hxξ => ?_, fun hchi => ?_⟩
  · have h := hclose hxξ
    have hl2 := lam_sq_le hc1.le
    have hS : Cg * (δ + 1 / c + (Cc * lam c) ^ 2 + 1 / c) ≤ Cfin * (δ + c⁻¹) := by
      rw [one_div c, mul_pow]
      have h1 : Cc ^ 2 * lam c ^ 2 ≤ Cc ^ 2 * (kp ^ 2 * c⁻¹) := mul_le_mul_of_nonneg_left hl2 (sq_nonneg _)
      have h2 : Cg * (δ + c⁻¹ + Cc ^ 2 * lam c ^ 2 + c⁻¹) ≤ Cg * (δ + c⁻¹ + Cc ^ 2 * (kp ^ 2 * c⁻¹) + c⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1]) hCg.le
      have h3 : Cg * (δ + c⁻¹ + Cc ^ 2 * (kp ^ 2 * c⁻¹) + c⁻¹) ≤ Ccl * (δ + c⁻¹) := by
        rw [hCcl]
        have hq : 0 ≤ Cg * (Cc ^ 2 * kp ^ 2 + 1) * δ := by positivity
        nlinarith only [hq]
      have h4 : Ccl * (δ + c⁻¹) ≤ Cfin * (δ + c⁻¹) := mul_le_mul_of_nonneg_right hCcl_le (by positivity)
      linarith only [h2, h3, h4]
    have hY : 0 ≤ 2 * Real.sqrt (2 / (3 * x)) * |(D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| := by positivity
    unfold cpreScale at h; rw [mul_assoc] at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_right hS hY)
  · have hxrb : x < xiStar + rxb := hx2.trans_lt (hxs'.trans_le (by linarith [hrx_b]))
    have hΨτ : ∀ τ : ℝ, 0 < τ → |UpperE0.psiDeltaOf D.toOuterTipDatum δ τ| ≤ CE := fun τ hτ => by
      have h1 := ((hE0 δ hδpos hδ4).2 τ hτ).1
      have h2 : (1 + τ) ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      calc |UpperE0.psiDeltaOf D.toOuterTipDatum δ τ| ≤ CE * (1 + τ) ^ (-(1 / 2) : ℝ) := h1
        _ ≤ CE * 1 := mul_le_mul_of_nonneg_left h2 hCE.le
        _ = CE := mul_one _
    have h := hband' P0 c d x (Cc * lam c) F ψt rfl hcc₄ hd hM0 le_rfl hFd' hFb' hFh' hFre hψd' hψb' hψneg hG hH hchi hxrb hΨτ
    rw [← hxpt] at h
    exact abs_le_mul_mono' hCb hCb_le h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperE4_cpre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperE4_cpre

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperE4_cpreOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperE4_cpreOf

end FormalResearch.ModularBootstrap.FiveTerm
