module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1XChain
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1XAlg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperBound

/-!
# FIVE-U package E1, the size of the quantile curve and its derivatives (Lemma C11 (1), taper derivative clauses)

With `ε = λ a^{2/3}` and `r = χ^sh_a - ξ_*`, for `1 ≤ a ≤ k_tip c/4` and `c` large (`chiSh_sizes`):
`ε ≍ r ≤ 1`, `c r ≥ 1`, `X' ≍ ε/a`, `|X''| ≤ C X'/a`, `|X'''| ≤ C X'/a²`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- The scale `ε = λ a^{2/3}`. -/
noncomputable def epsA (c a : ℝ) : ℝ := lam c * a ^ (2 / 3 : ℝ)

lemma epsA_pos {c a : ℝ} (hc : 0 < c) (ha : 0 < a) : 0 < epsA c a := by
  unfold epsA lam lambdaComb
  have := kTip_pos
  positivity

lemma epsA_cube {c a : ℝ} (hc : 0 < c) (ha : 0 < a) : (kTip * c) ^ 2 * epsA c a ^ 3 = a ^ 2 := by
  have hk := kTip_pos
  unfold epsA
  rw [mul_pow (lam c), show lam c = lambdaComb c from rfl, lambdaComb_cube hc]
  have : (a ^ (2 / 3 : ℝ)) ^ 3 = a ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  rw [this]
  field_simp

lemma epsA_le {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hac : a ≤ kTip / 4 * c) : epsA c a ≤ 2 / 5 := by
  have hk := kTip_pos
  have h1 := epsA_cube hc ha
  have hε := epsA_pos hc ha
  have h2 : a ^ 2 ≤ (kTip * c / 4) ^ 2 := pow_le_pow_left₀ ha.le (by linarith) 2
  have h3 : epsA c a ^ 3 ≤ (2 / 5) ^ 3 := by
    have hkc : 0 < (kTip * c) ^ 2 := by positivity
    have : (kTip * c) ^ 2 * epsA c a ^ 3 ≤ (kTip * c) ^ 2 * (1 / 16) := by
      rw [h1]; nlinarith only [h2, hkc]
    have := le_of_mul_le_mul_left this hkc
    linarith only [this]
  exact (pow_le_pow_iff_left₀ hε.le (by norm_num) (by norm_num)).mp h3

lemma one_le_c_mul_epsA {c a : ℝ} (hc : 0 < c) (ha : 1 ≤ a) (hcl : 1 ≤ c * lam c) : 1 ≤ c * epsA c a := by
  have hl : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have h1 : 1 ≤ a ^ (2 / 3 : ℝ) := Real.one_le_rpow ha (by norm_num)
  unfold epsA
  nlinarith only [hcl, h1, hl, hc, mul_pos hc hl]


lemma rpow_neg_five_half_mul {r : ℝ} (hr : 0 < r) : r ^ (-(5 : ℝ) / 2) * (r ^ 2 * √r) = 1 := by
  have h1 : r ^ 2 * √r = r ^ (5 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hr, Real.rpow_natCast]
  rw [h1, ← Real.rpow_add hr]
  norm_num

/-- `M_c'''` at a point `x > ξ_*` is `c ρ_U''/2 + δφ'''/(2π)`, and the weighted bound
`|M_c'''| r² √r ≤ c C_ρ ρ_U √r/2 + C_3/(2π)` holds for `r = x - ξ_* ≤ 1`, `0 ≤ δ ≤ 1`. -/
lemma McOf_third_bound (D : OuterStripDatum) (P : CutoffParams) {Cρ C3 c : ℝ} (hc : 0 < c)
    (hCρ : ∀ {x : ℝ}, xiStar < x → rhoUDeriv x * (x - xiStar) ≤ Cρ * rhoU x ∧
      |rhoUDeriv2 x| * (x - xiStar) ^ 2 ≤ Cρ * rhoU x)
    (hC3 : 0 ≤ C3) (h3 : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ x : ℝ, xiStar < x →
      DifferentiableAt ℝ (deriv (deriv (D.dphi δ))) x ∧
      |deriv (deriv (deriv (D.dphi δ))) x| ≤ C3 * ((min (x - xiStar) 1) ^ (-(5 : ℝ) / 2) * Real.exp (-(D.decayRateX * x))))
    (hδ0 : 0 ≤ delta P c) (hδ1 : delta P c ≤ 1) {x : ℝ} (hx : xiStar < x) (hr1 : x - xiStar ≤ 1) :
    |deriv (deriv (deriv (McOf D P c))) x| * ((x - xiStar) ^ 2 * √(x - xiStar)) ≤
      c * Cρ * rhoU x * √(x - xiStar) / 2 + C3 / (2 * π) := by
  have hpi := Real.pi_pos
  obtain ⟨hdiff, hb⟩ := h3 (delta P c) hδ0 hδ1 x hx
  have hD := hasDerivAt_deriv_deriv_McOf D P (c := c) (δ := delta P c) rfl hx hdiff
  rw [hD.deriv]
  set r := x - xiStar with hr
  have hr0 : 0 < r := sub_pos.mpr hx
  have hs : 0 < √r := Real.sqrt_pos.mpr hr0
  have hr2s : 0 < r ^ 2 * √r := by positivity
  have hmin : min r 1 = r := min_eq_left hr1
  rw [hmin] at hb
  have hE : Real.exp (-(D.decayRateX * x)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 < x := xiStar_pos.trans hx
    have := D.hDecayRateX_pos
    nlinarith
  have hE0 := Real.exp_pos (-(π * x))
  have hb' : |deriv (deriv (deriv (D.dphi (delta P c)))) x| * (r ^ 2 * √r) ≤ C3 := by
    calc |deriv (deriv (deriv (D.dphi (delta P c)))) x| * (r ^ 2 * √r)
        ≤ (C3 * (r ^ (-(5 : ℝ) / 2) * Real.exp (-(D.decayRateX * x)))) * (r ^ 2 * √r) :=
          mul_le_mul_of_nonneg_right hb hr2s.le
      _ = C3 * Real.exp (-(D.decayRateX * x)) * (r ^ (-(5 : ℝ) / 2) * (r ^ 2 * √r)) := by ring
      _ = C3 * Real.exp (-(D.decayRateX * x)) := by rw [rpow_neg_five_half_mul hr0, mul_one]
      _ ≤ C3 * 1 := mul_le_mul_of_nonneg_left hE hC3
      _ = C3 := mul_one _
  have hρ2 := (hCρ hx).2
  rw [← hr] at hρ2
  have t1 : |c * rhoUDeriv2 x / 2| * (r ^ 2 * √r) ≤ c * Cρ * rhoU x * √r / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hc, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ2 hs.le) hc.le
    calc c * |rhoUDeriv2 x| / 2 * (r ^ 2 * √r) = c * (|rhoUDeriv2 x| * r ^ 2 * √r) / 2 := by ring
      _ ≤ c * (Cρ * rhoU x * √r) / 2 := by linarith only [this]
      _ = _ := by ring
  have t2 : |deriv (deriv (deriv (D.dphi (delta P c)))) x / (2 * π)| * (r ^ 2 * √r) ≤ C3 / (2 * π) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    calc |deriv (deriv (deriv (D.dphi (delta P c)))) x| / (2 * π) * (r ^ 2 * √r)
        = (|deriv (deriv (deriv (D.dphi (delta P c)))) x| * (r ^ 2 * √r)) / (2 * π) := by ring
      _ ≤ C3 / (2 * π) := div_le_div_of_nonneg_right hb' (by positivity)
  have t3 := mul_le_mul_of_nonneg_right (abs_add_le (c * rhoUDeriv2 x / 2)
    (deriv (deriv (deriv (D.dphi (delta P c)))) x / (2 * π))) hr2s.le
  nlinarith only [t1, t2, t3]

lemma Mc_third_bound (P : CutoffParams) {Cρ C3 c : ℝ} (hc : 0 < c)
    (hCρ : ∀ {x : ℝ}, xiStar < x → rhoUDeriv x * (x - xiStar) ≤ Cρ * rhoU x ∧
      |rhoUDeriv2 x| * (x - xiStar) ^ 2 ≤ Cρ * rhoU x)
    (hC3 : 0 ≤ C3) (h3 : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ x : ℝ, xiStar < x →
      DifferentiableAt ℝ (deriv (deriv (dphi δ))) x ∧
      |deriv (deriv (deriv (dphi δ))) x| ≤ C3 * ((min (x - xiStar) 1) ^ (-(5 : ℝ) / 2) * Real.exp (-(π * x))))
    (hδ0 : 0 ≤ delta P c) (hδ1 : delta P c ≤ 1) {x : ℝ} (hx : xiStar < x) (hr1 : x - xiStar ≤ 1) :
    |deriv (deriv (deriv (Mc P c))) x| * ((x - xiStar) ^ 2 * √(x - xiStar)) ≤
      c * Cρ * rhoU x * √(x - xiStar) / 2 + C3 / (2 * π) :=
  McOf_third_bound virasoroOuterStripDatum P hc hCρ hC3 h3 hδ0 hδ1 hx hr1


lemma airySitePhi_le_rpow {a : ℝ} (ha : 1 ≤ a) : airySitePhi a ≤ a ^ (2 / 3 : ℝ) := by
  unfold airySitePhi
  exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)

/-- **Sizes of the quantile curve** over `E : OuterStripDatum`: for `1 ≤ a ≤ k_tip c/4` and `c` large, with `ε = λ a^{2/3}`, `r = χ^sh_a - ξ_*`:
`K⁻¹ ε ≤ r ≤ min(1, 5ε/2)`, `c r ≥ 1`, `K⁻¹ ε ≤ a X' ≤ K ε`, `|X''| a ≤ K X'`, `|X'''| a² ≤ K X'`.  Class: proved. -/
theorem chiShOf_sizes (E : OuterStripDatum) (P : CutoffParams) : ∃ K : ℝ, 1 ≤ K ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
    a ≤ kTip / 4 * c →
    xiStar < chiShOf E P c a ∧ K⁻¹ * epsA c a ≤ chiShOf E P c a - xiStar ∧ chiShOf E P c a - xiStar ≤ 5 / 2 * epsA c a ∧
    chiShOf E P c a - xiStar ≤ 1 ∧ 1 ≤ c * (chiShOf E P c a - xiStar) ∧ 0 < xj1Of E P c a ∧
    K⁻¹ * epsA c a ≤ a * xj1Of E P c a ∧ a * xj1Of E P c a ≤ K * epsA c a ∧
    |xj2Of E P c a| * a ≤ K * xj1Of E P c a ∧ |xj3Of E P c a| * a ^ 2 ≤ K * xj1Of E P c a := by
  obtain ⟨c1q, hc1q, hq⟩ := quantile_clausesOf E P
  obtain ⟨c1r, hc1r, hrad⟩ := radiusOf_le E P
  obtain ⟨c1c, hc1c, hrc⟩ := rc_quantileOf E P 1
  obtain ⟨Cρ, hCρ, hρ⟩ := rhoU_deriv_ratio_bounds
  obtain ⟨C3, hC3, h3⟩ := dphiOf_third E
  obtain ⟨cL, hcL, hL⟩ := lam_mul_large 1
  have hk := kTip_pos
  have hpi := Real.pi_pos
  set Kρ : ℝ := 3 * kTip + 4 / 3 with hKρ
  have hKρ0 : 0 < Kρ := by positivity
  set κ : ℝ := min 1 ((kTip / (256 * Kρ)) ^ 2) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  set D : ℝ := C3 / (2 * π) with hD
  have hD0 : 0 < D := by positivity
  set K3 : ℝ := 2048 * Cρ + 4096 * D / (3 * kTip) with hK3
  have hK30 : 0 < K3 := by positivity
  set K : ℝ := κ⁻¹ + 40 + (27 * Kρ / kTip + 1) + 16 + (K3 + 768) + 1 with hK
  have hK0 : 0 < 27 * Kρ / kTip := by positivity
  have hKκ : κ⁻¹ ≤ K := by
    have : 0 < κ⁻¹ := inv_pos.mpr hκ0
    rw [hK]; linarith
  have hK1 : 1 ≤ K := by
    have : 0 < κ⁻¹ := inv_pos.mpr hκ0
    rw [hK]; linarith
  refine ⟨K, hK1, max (max (max c1q c1r) (max c1c cL)) ((16 * P.Kδ) ^ 2 + 1), ?_, fun c hc a ha hac => ?_⟩
  · refine le_trans hc1q ?_
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcq, hcr⟩, hcc, hcL'⟩, hcK⟩ := hc
  have hKd := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hM, hM2, hr1, hr2, h4, h6⟩ := hq c hcq a ha
  obtain ⟨hlt, -, hrc1⟩ := hrc c hcc a (by linarith)
  have hrr := hrad c hcr a ha
  set x := chiShOf E P c a with hx
  set r := x - xiStar with hr
  have hr0 : 0 < r := sub_pos.mpr hlt
  set ε := epsA c a with hεdef
  have hε0 : 0 < ε := epsA_pos hc0 ha0
  have hεc := epsA_cube hc0 ha0
  have hε2 : ε ≤ 2 / 5 := epsA_le hc0 ha0 hac
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hrε : r ≤ 5 / 2 * ε := by
    have h1 := airySitePhi_le_rpow ha
    have := mul_le_mul_of_nonneg_left h1 hlam0.le
    unfold epsA at hεdef
    rw [hεdef]
    nlinarith only [hrr, this]
  have hr1' : r ≤ 1 := by linarith only [hrε, hε2]
  have hrc1' : 1 ≤ c * r := hrc1
  -- positivity of `M_c'` and the ratio bounds
  have hρpos := rhoU_pos hlt
  have hρl : 3 * kTip * √r ≤ rhoU x := rhoU_ge_sqrt hlt.le
  have hρu : rhoU x ≤ Kρ * √r := rhoU_le_sqrt hlt.le hr1'
  have hcρ : 0 < c * rhoU x := mul_pos hc0 hρpos
  have hM1 : 0 < deriv (McOf E P c) x := by
    have := hr1; have h16 : (16 : ℝ)⁻¹ ≤ deriv (McOf E P c) x / (c * rhoU x) := hr1
    have : 0 < deriv (McOf E P c) x / (c * rhoU x) := lt_of_lt_of_le (by norm_num) h16
    exact (div_pos_iff_of_pos_right hcρ).mp this
  have hMlo : c * rhoU x ≤ 16 * deriv (McOf E P c) x := by
    have h16 : (16 : ℝ)⁻¹ ≤ deriv (McOf E P c) x / (c * rhoU x) := hr1
    rw [le_div_iff₀ hcρ] at h16
    linarith only [h16]
  have hMhi : deriv (McOf E P c) x ≤ 16 * (c * rhoU x) := by
    have h16 : deriv (McOf E P c) x / (c * rhoU x) ≤ 16 := hr2
    rwa [div_le_iff₀ hcρ] at h16
  have h4' : a ≤ 16 * (deriv (McOf E P c) x * r) := by
    have := h4
    rw [div_le_div_iff₀ (mul_pos hM1 hr0) ha0] at this
    linarith only [this]
  have h6' : |deriv (deriv (McOf E P c)) x| * a ≤ 16 * deriv (McOf E P c) x ^ 2 := by
    have := h6
    rw [div_le_div_iff₀ (by positivity) ha0] at this
    linarith only [this]
  have hk4 := hk
  -- sizes
  have e1 := alg_r_lower hk hc0 ha0 hε0 hεc hr0 hKρ0 hρpos.le hρu hM1 hMhi h4'
  obtain ⟨e2, e3⟩ := alg_x1 hk hc0 ha0 hε0 hεc hr0 hrε hKρ0 hρpos.le hρu hM1 hMhi h4'
  have e4 := alg_x2 (M2 := deriv (deriv (McOf E P c)) x) ha0 hM1 h6'
  have hδ0 : 0 ≤ delta P c := (delta_pos P hc1').le
  have hδ1 : delta P c ≤ 1 := (delta_lt_quarter P hcK).le.trans (by norm_num)
  have hM3b := McOf_third_bound E P hc0 (fun {x} hx => hρ hx) hC3.le (fun δ h0 h1 x hx => h3 δ h0 h1 x hx) hδ0 hδ1 hlt hr1'
  have e5 := alg_m3 hk hc0 ha0 hr0 hM1 hCρ.le hD0.le hMlo hρl h4' hrc1' hM3b
  have e6 := alg_x3 (M3 := deriv (deriv (deriv (McOf E P c))) x) ha0 hM1 h6' e5 hK30.le
  have hX1 : xj1Of E P c a = (deriv (McOf E P c) x)⁻¹ := rfl
  have hX2 : xj2Of E P c a = -(deriv (deriv (McOf E P c)) x * ((deriv (McOf E P c) x)⁻¹) ^ 3) := rfl
  have hX3 : xj3Of E P c a = -(deriv (deriv (deriv (McOf E P c))) x * ((deriv (McOf E P c) x)⁻¹) ^ 4 +
      3 * deriv (deriv (McOf E P c)) x * ((deriv (McOf E P c) x)⁻¹) ^ 2 * (-(deriv (deriv (McOf E P c)) x * ((deriv (McOf E P c) x)⁻¹) ^ 3))) := rfl
  have hX10 : 0 < xj1Of E P c a := by rw [hX1]; exact inv_pos.mpr hM1
  have hκε : κ * ε ≤ r := e1
  refine ⟨hlt, ?_, hrε, hr1', hrc1', hX10, ?_, ?_, ?_, ?_⟩
  · have : κ⁻¹ ≤ K := hKκ
    have h1 : K⁻¹ ≤ κ := by
      rw [← inv_inv κ]; exact inv_anti₀ (inv_pos.mpr hκ0) hKκ
    exact (mul_le_mul_of_nonneg_right h1 hε0.le).trans hκε
  · -- ε/K ≤ a X'
    have h1 : ε ≤ (27 * Kρ / kTip + 1) * (a * (deriv (McOf E P c) x)⁻¹) := e3
    have h2 : (27 * Kρ / kTip + 1) ≤ K := by rw [hK]; have := inv_pos.mpr hκ0; linarith
    have hp : 0 ≤ a * (deriv (McOf E P c) x)⁻¹ := by positivity
    have h3' : ε ≤ K * (a * xj1Of E P c a) := by
      rw [hX1]; calc ε ≤ _ := h1
        _ ≤ K * (a * (deriv (McOf E P c) x)⁻¹) := mul_le_mul_of_nonneg_right h2 hp
    have hKp : 0 < K := by linarith
    rw [inv_mul_le_iff₀ hKp]
    exact h3'
  · -- a X' ≤ K ε
    have h2 : 40 ≤ K := by rw [hK]; have := inv_pos.mpr hκ0; linarith
    have : a * xj1Of E P c a ≤ 40 * ε := by rw [hX1]; linarith only [e2, mul_comm a (deriv (McOf E P c) x)⁻¹]
    linarith only [this, mul_le_mul_of_nonneg_right h2 hε0.le]
  · have h2 : 16 ≤ K := by rw [hK]; have := inv_pos.mpr hκ0; linarith
    rw [hX2, hX1]
    exact e4.trans (mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hM1.le))
  · have h2 : K3 + 768 ≤ K := by rw [hK]; have := inv_pos.mpr hκ0; linarith
    rw [hX3, hX1]
    exact e6.trans (mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hM1.le))

/-- **Sizes of the quantile curve**, Virasoro instance of `chiShOf_sizes`. -/
theorem chiSh_sizes (P : CutoffParams) : ∃ K : ℝ, 1 ≤ K ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
    a ≤ kTip / 4 * c →
    xiStar < chiSh P c a ∧ K⁻¹ * epsA c a ≤ chiSh P c a - xiStar ∧ chiSh P c a - xiStar ≤ 5 / 2 * epsA c a ∧
    chiSh P c a - xiStar ≤ 1 ∧ 1 ≤ c * (chiSh P c a - xiStar) ∧ 0 < xj1 P c a ∧
    K⁻¹ * epsA c a ≤ a * xj1 P c a ∧ a * xj1 P c a ≤ K * epsA c a ∧
    |xj2 P c a| * a ≤ K * xj1 P c a ∧ |xj3 P c a| * a ^ 2 ≤ K * xj1 P c a :=
  chiShOf_sizes virasoroOuterStripDatum P

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.chiShOf_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiShOf_sizes

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.chiSh_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiSh_sizes

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
