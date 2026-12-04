module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDetuning
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum

/-!
# FIVE-U package E1, the pair heights `η_k` outside the middle band (Lemma C11 (1), `cts:design`)

* `heights_low`: for `2 ≤ k ≤ n_0` the height is `η_k = C_I c^{-1/6} δ^{1/2}`, so `cosh(2πη_k) - 1 > 0` (the clip is inactive),
  `η_k² = C_I² c^{-1/3} δ ≤ λ` and `η_k < 1/4` for `c` large (the threshold depends on `P`, as in `UniformEst`).
* `heights_high`: for `k > N_split` the height is the Region-II profile `η_II(χ^sh_k)`: `cosh(2πη_k) - 1 > 0`, `η_k < 1/4`
  (`R_δ ≤ √2 < cosh(π/2) - 1 - ...`) and `η_k² ≤ C λ k^{2/3}` (`R_δ ≤ C y² ≤ C (x - ξ_*)`, `χ^sh_k - ξ_* ≤ (5/2) λ Φ_k`), with `C` absolute.
* `eps_of_eta`: `0 ≤ η ≤ 1/4` gives `0 ≤ ε'_k ≤ min(1/8, 10 λ)` (`1/M_c'(χ^sh_k) ≤ 40 λ`).

The middle band `n_0 < k ≤ N_split` (the `q_sub` correction) is not here.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

lemma exists_rpow_neg_le {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → c ^ (-p) ≤ ε := by
  obtain ⟨c0, h⟩ := eventually_atTop.mp ((tendsto_rpow_neg_atTop hp).eventually (gt_mem_nhds hε))
  exact ⟨max c0 1, le_max_right _ _, fun c hc => (h c ((le_max_left _ _).trans hc)).le⟩

lemma lam_eq {c : ℝ} (hc : 0 < c) : lam c = kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) := by
  unfold lam lambdaComb
  exact Real.mul_rpow (by have := kTip_pos; positivity) hc.le

lemma etaOfCoshm1_nonneg (r : ℝ) : 0 ≤ etaOfCoshm1 r := by
  unfold etaOfCoshm1
  have : 1 ≤ 1 + max r 0 := by linarith [le_max_right r 0]
  have := Real.arcosh_nonneg this
  positivity

lemma cosh_two_pi_eta {r : ℝ} (hr : 0 < r) : Real.cosh (2 * π * etaOfCoshm1 r) = 1 + r := by
  have hpi := Real.pi_pos
  unfold etaOfCoshm1
  rw [max_eq_left hr.le, show 2 * π * (Real.arcosh (1 + r) / (2 * π)) = Real.arcosh (1 + r) by field_simp]
  exact Real.cosh_arcosh (by linarith)

lemma one_add_sq_div_two_le_cosh' {y : ℝ} (hy : 0 ≤ y) : 1 + y ^ 2 / 2 ≤ Real.cosh y := by
  have hpi := Real.pi_pos
  have h := cosh_eq_one_add_two_sinh_sq (y / π)
  rw [mul_div_cancel₀ _ hpi.ne'] at h
  have h2 : y / 2 ≤ Real.sinh (y / 2) := Real.self_le_sinh_iff.mpr (by positivity)
  nlinarith only [h, h2, hy]

/-- `η² ≤ r/(2π²)` for `r = cosh(2πη) - 1 > 0`. -/
lemma eta_sq_le {r : ℝ} (hr : 0 < r) : etaOfCoshm1 r ^ 2 ≤ r / (2 * π ^ 2) := by
  have hpi := Real.pi_pos
  have h := cosh_two_pi_eta hr
  have h0 := etaOfCoshm1_nonneg r
  have h1 := one_add_sq_div_two_le_cosh' (y := 2 * π * etaOfCoshm1 r) (by positivity)
  rw [h] at h1
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [h1]

lemma eta_lt_quarter {r : ℝ} (hr : 0 < r) (h : 1 + r < Real.cosh (π / 2)) : etaOfCoshm1 r < 1 / 4 := by
  have hpi := Real.pi_pos
  unfold etaOfCoshm1
  rw [max_eq_left hr.le, div_lt_iff₀ (by positivity)]
  have := (Real.arcosh_lt_arcosh (by linarith) (Real.cosh_pos _)).mpr h
  rw [Real.arcosh_cosh (by positivity)] at this
  linarith

/-! ### `1/M_c'(χ^sh_a) ≤ 40 λ` and the `ε'_k` -/

lemma airySitePhi_le {a : ℝ} (ha : 1 ≤ a) : airySitePhi a ≤ a := by
  have h3 := airySitePhi_cube (a := a) (by linarith)
  have h0 : 0 ≤ airySitePhi a := Real.rpow_nonneg (by linarith) _
  by_contra hcon
  push Not at hcon
  have : a ^ 3 < airySitePhi a ^ 3 := pow_lt_pow_left₀ hcon (by linarith) (by norm_num)
  nlinarith only [this, h3, ha, sq_nonneg a]

/-- `1/M_c'(χ^sh_a) ≤ 40 λ` for `c` large and `a ≥ 1`, over `D : OuterStripDatum`. -/
theorem invMcOf_le (D : OuterStripDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
    0 < deriv (McOf D P c) (chiShOf D P c a) ∧ 1 / deriv (McOf D P c) (chiShOf D P c a) ≤ 40 * lam c := by
  obtain ⟨c1q, hc1q, hq⟩ := quantile_clausesOf D P
  obtain ⟨c1r, hc1r, hr⟩ := radiusOf_le D P
  obtain ⟨c1s, hc1s, hs⟩ := quantile_N_boundsOf D P
  refine ⟨max (max c1q c1r) c1s, le_trans hc1q (le_trans (le_max_left _ _) (le_max_left _ _)), fun c hc a ha => ?_⟩
  have hcq : c1q ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcr : c1r ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcs : c1s ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1q]
  obtain ⟨-, -, h3, -, h5, -⟩ := hq c hcq a ha
  obtain ⟨hlt, -, -, -⟩ := hs c hcs a ha
  have hr0 : 0 < chiShOf D P c a - xiStar := sub_pos.mpr hlt
  have hρ := rhoU_pos hlt
  have hMp : 0 < deriv (McOf D P c) (chiShOf D P c a) := by
    have : (16 : ℝ)⁻¹ ≤ deriv (McOf D P c) (chiShOf D P c a) / (c * rhoU (chiShOf D P c a)) := h3
    have h4 : 0 < deriv (McOf D P c) (chiShOf D P c a) / (c * rhoU (chiShOf D P c a)) := lt_of_lt_of_le (by norm_num) this
    exact (div_pos_iff_of_pos_right (by positivity)).mp h4
  refine ⟨hMp, ?_⟩
  have hrad := hr c hcr a ha
  have hΦ := airySitePhi_le ha
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have ha0 : 0 < a := by linarith
  -- 1/(Mc' r) ≤ 16/a  ⟹  1/Mc' ≤ 16 r / a
  have h6 : 1 / deriv (McOf D P c) (chiShOf D P c a) ≤ 16 * (chiShOf D P c a - xiStar) / a := by
    rw [div_le_div_iff₀ hMp ha0]
    have := h5
    rw [div_le_div_iff₀ (mul_pos hMp hr0) ha0] at this
    nlinarith only [this]
  refine h6.trans ?_
  rw [div_le_iff₀ ha0]
  have : chiShOf D P c a - xiStar ≤ 5 / 2 * lam c * a := hrad.trans (by
    have := mul_le_mul_of_nonneg_left hΦ (by positivity : (0 : ℝ) ≤ 5 / 2 * lam c)
    linarith only [this])
  nlinarith only [this, hlam0]

/-- `1/M_c'(χ^sh_a) ≤ 40 λ`, Virasoro instance of `invMcOf_le`. -/
theorem invMc_le (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
    0 < deriv (Mc P c) (chiSh P c a) ∧ 1 / deriv (Mc P c) (chiSh P c a) ≤ 40 * lam c :=
  invMcOf_le virasoroOuterStripDatum P

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.invMcOf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms invMcOf_le

private lemma eps_of_eta_gen (D : OuterStripDatum) (P : CutoffParams) (η : ℝ → ℕ → ℝ)
    (hη : ∀ c k, 0 ≤ η c k) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 1 ≤ k →
      η c k ≤ 1 / 4 →
      0 ≤ η c k / deriv (McOf D P c) (chiShOf D P c (k : ℝ)) ∧
      η c k / deriv (McOf D P c) (chiShOf D P c (k : ℝ)) ≤ 1 / 8 ∧
      η c k / deriv (McOf D P c) (chiShOf D P c (k : ℝ)) ≤ 10 * lam c := by
  obtain ⟨c1i, hc1i, hi⟩ := invMcOf_le D P
  obtain ⟨cl, hcl, hL⟩ := lam_le_of_large (show 0 < 1 / 80 by norm_num)
  refine ⟨max c1i cl, le_trans hc1i (le_max_left _ _), fun c hc k hk he => ?_⟩
  obtain ⟨hMp, hMi⟩ := hi c ((le_max_left _ _).trans hc) (k : ℝ) (by exact_mod_cast hk)
  have hlam := hL c ((le_max_right _ _).trans hc)
  have h0 : 0 ≤ η c k := hη c k
  have hlam0 : 0 < lam c := by
    have : 0 < c := by linarith [(le_max_left c1i cl).trans hc, hc1i]
    unfold lam lambdaComb; have := kTip_pos; positivity
  have e : η c k / deriv (McOf D P c) (chiShOf D P c (k : ℝ)) =
      η c k * (1 / deriv (McOf D P c) (chiShOf D P c (k : ℝ))) := by ring
  rw [e]
  refine ⟨by positivity, ?_, ?_⟩
  · have := mul_le_mul he hMi (by positivity) (by norm_num)
    nlinarith only [this, hlam]
  · have := mul_le_mul he hMi (by positivity) (by norm_num)
    nlinarith only [this, hlam0]

/-- `0 ≤ η ≤ 1/4` gives `0 ≤ ε'_k ≤ min(1/8, 10 λ)` over `D : UpperDatum`. -/
theorem eps_of_etaOf (D : UpperDatum) (P : UpperParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 1 ≤ k →
    etaOf D P c k ≤ 1 / 4 → 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8 ∧ epsPrimeOf D P c k ≤ 10 * lam c :=
  eps_of_eta_gen D.toOuterStripDatum P.toCutoffParams (etaOf D P) (fun _ _ => etaOfCoshm1_nonneg _)

/-- `0 ≤ η ≤ 1/4` gives `0 ≤ ε'_k ≤ min(1/8, 10 λ)`, Virasoro instance. -/
theorem eps_of_eta (P : UpperParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 1 ≤ k →
    eta P c k ≤ 1 / 4 → 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8 ∧ epsPrime P c k ≤ 10 * lam c :=
  eps_of_eta_gen virasoroOuterStripDatum P.toCutoffParams (eta P) (fun _ _ => etaOfCoshm1_nonneg _)


/-! ### `2 ≤ k ≤ n_0` -/

lemma rpow_neg_sixth_sq {c : ℝ} (hc : 0 < c) : (c ^ (-(1 / 6) : ℝ)) ^ 2 = c ^ (-(1 / 3) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num

lemma rpow_third_mul_inv_sqrt {c : ℝ} (hc : 0 < c) :
    c ^ (-(1 / 3) : ℝ) * (1 / √c) = c ^ (-(2 / 3) : ℝ) * c ^ (-(1 / 6) : ℝ) := by
  rw [Real.sqrt_eq_rpow, one_div (c ^ (1 / 2 : ℝ)), ← Real.rpow_neg hc.le, ← Real.rpow_add hc, ← Real.rpow_add hc]
  norm_num

/-- Low-index pair heights (`2 ≤ k ≤ n_0`) over `D : UpperDatum`. -/
theorem heights_lowOf (D : UpperDatum) (P : UpperParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 2 ≤ k → k ≤ P.n0 →
    0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ etaOf D P c k ^ 2 ≤ lam c := by
  have hk := kTip_pos
  have hK := P.Kδ_pos
  have hCI := P.one_le_CI
  set A : ℝ := 2 * P.CI ^ 2 * P.Kδ with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨c1a, hc1a, ha⟩ := exists_rpow_neg_le (p := 1 / 6) (by norm_num) (show 0 < kTip ^ (-(2 / 3) : ℝ) / A by positivity)
  obtain ⟨cl, hcl, hL⟩ := lam_le_of_large (show 0 < 1 / 20 by norm_num)
  refine ⟨max (max c1a cl) ((16 * P.Kδ) ^ 2 + 2), ?_, fun c hc k hk2 hkn => ?_⟩
  · exact le_trans hc1a (le_trans (le_max_left _ _) (le_max_left _ _))
  have hca : c1a ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hccl : cl ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcK : (16 * P.Kδ) ^ 2 + 2 ≤ c := (le_max_right _ _).trans hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδle := delta_le P.toCutoffParams hc1'.le
  have hz0 : 0 < c ^ (-(1 / 6) : ℝ) := Real.rpow_pos_of_pos hc0 _
  set y : ℝ := 2 * π * (P.CI * c ^ (-(1 / 6) : ℝ) * (delta P.toCutoffParams c) ^ (1 / 2 : ℝ)) with hy
  have hδh : 0 < (delta P.toCutoffParams c) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hδ0 _
  have hy0 : 0 < y := by rw [hy]; have := Real.pi_pos; positivity
  have hcosh : coshm1Of D P c k = Real.cosh y - 1 := by
    unfold coshm1Of; simp only [hkn, ↓reduceIte]; rfl
  have hcpos : 0 < coshm1Of D P c k := by
    rw [hcosh]; have := (Real.one_lt_cosh.mpr hy0.ne'); linarith
  have heta : etaOf D P c k = P.CI * c ^ (-(1 / 6) : ℝ) * (delta P.toCutoffParams c) ^ (1 / 2 : ℝ) := by
    unfold etaOf etaOfCoshm1
    rw [hcosh, max_eq_left (by linarith), add_sub_cancel, Real.arcosh_cosh hy0.le, hy]
    have := Real.pi_pos
    field_simp
  have hη2 : etaOf D P c k ^ 2 = P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c := by
    rw [heta, mul_pow, mul_pow, rpow_neg_sixth_sq hc0, ← Real.sqrt_eq_rpow, Real.sq_sqrt hδ0.le]
  have hlam := lam_eq hc0
  have hη2le : etaOf D P c k ^ 2 ≤ lam c := by
    rw [hη2, hlam]
    have h1 : delta P.toCutoffParams c ≤ 2 * P.Kδ * (1 / √c) := by
      have := hδle; rw [mul_one_div]; exact this
    have h2 : P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c ≤
        P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * (2 * P.Kδ * (1 / √c)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * (2 * P.Kδ * (1 / √c)) =
        A * c ^ (-(1 / 6) : ℝ) * c ^ (-(2 / 3) : ℝ) := by
      have := rpow_third_mul_inv_sqrt hc0
      rw [hA]
      calc P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * (2 * P.Kδ * (1 / √c))
          = 2 * P.CI ^ 2 * P.Kδ * (c ^ (-(1 / 3) : ℝ) * (1 / √c)) := by ring
        _ = _ := by rw [this]; ring
    have h4 : A * c ^ (-(1 / 6) : ℝ) ≤ kTip ^ (-(2 / 3) : ℝ) := by
      have := ha c hca
      rw [le_div_iff₀ hA0] at this
      linarith only [this]
    have h5 : 0 < c ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
    calc _ ≤ _ := h2
      _ = A * c ^ (-(1 / 6) : ℝ) * c ^ (-(2 / 3) : ℝ) := h3
      _ ≤ kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) := mul_le_mul_of_nonneg_right h4 h5.le
  refine ⟨hcpos, ?_, hη2le⟩
  have h0 : 0 ≤ etaOf D P c k := etaOfCoshm1_nonneg _
  have hl := hL c hccl
  by_contra hcon
  push Not at hcon
  nlinarith only [hcon, hη2le, hl, h0]

/-- Low-index pair heights (`2 ≤ k ≤ n_0`), Virasoro instance of `heights_lowOf`. -/
theorem heights_low (P : UpperParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 2 ≤ k → k ≤ P.n0 →
    0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ eta P c k ^ 2 ≤ lam c := by
  obtain ⟨c1, hc1, h⟩ := heights_lowOf virasoroUpperDatum P
  refine ⟨c1, hc1, fun c hc k hk2 hkn => ?_⟩
  rw [← coshm1Of_virasoro_low P c hkn, ← etaOf_virasoro_low P c hkn]
  exact h c hc k hk2 hkn


/-! ### `k > N_split`: the Region-II profile -/

lemma yOfX_mem {x : ℝ} (hx : xiStar < x) : 0 < yOfX x ∧ yOfX x < 1 := by
  have hg := cosh_div_sqrt_two_gt_one hx
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hc : √2 < Real.cosh (π * x) := by
    rwa [lt_div_iff₀ hs2, one_mul] at hg
  unfold yOfX
  constructor
  · apply Real.sqrt_pos.mpr
    exact div_pos (by linarith) (by linarith)
  · rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]
    linarith

lemma Rdel_facts {δ x : ℝ} (hx : xiStar < x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    0 < Rdel δ x ∧ Rdel δ x ≤ √2 ∧ Rdel δ x ≤ 7 * yOfX x ^ 2 := by
  obtain ⟨hy0, hy1⟩ := yOfX_mem hx
  unfold Rdel
  obtain ⟨hl, hu⟩ := detuneR_pow4_bounds hy0 hy1 hδ0 hδ1
  have hR := detuneR_le hy0 hy1 hδ0 (by linarith)
  set R := detuneR δ (yOfX x) with hRdef
  set y := yOfX x
  have hden : 0 < (δ + y) ^ 2 := by positivity
  have hRnn : 0 ≤ R := by
    rw [hRdef]; unfold detuneR
    have := (qSlit_bounds hy0 hy1).1
    exact div_nonneg (mul_nonneg ((sq_nonneg y).trans this) (norm_nonneg _)) (norm_nonneg _)
  have hp4 : 0 < R ^ 4 := lt_of_lt_of_le (by positivity) hl
  have hR0 : 0 < R := by
    by_contra h
    push Not at h
    have h' : R = 0 := le_antisymm h hRnn
    rw [h'] at hp4; norm_num at hp4
  refine ⟨hR0, hR, ?_⟩
  have h1 : y ^ 10 / (δ + y) ^ 2 ≤ y ^ 8 := by
    rw [div_le_iff₀ hden]
    have : y ^ 2 ≤ (δ + y) ^ 2 := by nlinarith only [hδ0, hy0]
    calc y ^ 10 = y ^ 8 * y ^ 2 := by ring
      _ ≤ y ^ 8 * (δ + y) ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : R ^ 4 ≤ (7 * y ^ 2) ^ 4 := by
    calc R ^ 4 ≤ 2048 * (y ^ 10 / (δ + y) ^ 2) := hu
      _ ≤ 2048 * y ^ 8 := by linarith only [h1]
      _ ≤ (7 * y ^ 2) ^ 4 := by nlinarith only [pow_pos hy0 8]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2

lemma epsTip_nonneg {c x : ℝ} (hx : xiStar < x) (hc : 0 < c) : 0 ≤ epsTip c x := by
  obtain ⟨hy0, hy1⟩ := yOfX_mem hx
  unfold epsTip
  have h1 : (yOfX x) ^ (-2 : ℤ) = ((yOfX x) ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  have h2 : 1 ≤ ((yOfX x) ^ 2)⁻¹ := by
    rw [one_le_inv₀ (by positivity)]; nlinarith only [hy0, hy1]
  have h3 : (yOfX x) ^ 2 ≤ 1 := by nlinarith only [hy0, hy1]
  have h4 : 0 ≤ (yOfX x) ^ (-2 : ℤ) - (yOfX x) ^ 2 := by rw [h1]; linarith
  have := betaTip_pos
  have := Real.pi_pos
  have : 0 < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
  positivity

/-- `0 < cosh(2πη_II) - 1 ≤ R_δ (1 + C_buf c^{-1} log c)`. -/
lemma coshm1II_facts (P : UpperParams) {c x : ℝ} (hc : 1 < c) (hx : xiStar < x) (hδ0 : 0 < delta P.toCutoffParams c)
    (hδ1 : delta P.toCutoffParams c ≤ 1 / 4) :
    0 < coshm1II P c x ∧
      coshm1II P c x ≤ Rdel (delta P.toCutoffParams c) x * (1 + P.Cbuf * (c ^ (-1 : ℝ) * Real.log c)) := by
  obtain ⟨hR0, -, -⟩ := Rdel_facts hx hδ0 hδ1
  have hc0 : 0 < c := by linarith
  have he := epsTip_nonneg hx hc0
  have hl : 0 ≤ Real.log c := Real.log_nonneg hc.le
  have hcl : 0 ≤ c ^ (-1 : ℝ) * Real.log c := mul_nonneg (Real.rpow_nonneg hc0.le _) hl
  have hCb := P.one_le_Cbuf
  unfold coshm1II
  set R := Rdel (delta P.toCutoffParams c) x
  constructor
  · have : 0 < R / (1 + epsTip c x) := div_pos hR0 (by linarith)
    have : 0 ≤ P.Cbuf * R * c ^ (-1 : ℝ) * Real.log c := by
      have : P.Cbuf * R * c ^ (-1 : ℝ) * Real.log c = P.Cbuf * R * (c ^ (-1 : ℝ) * Real.log c) := by ring
      rw [this]; positivity
    linarith
  · have h1 : R / (1 + epsTip c x) ≤ R := div_le_self hR0.le (by linarith)
    have e : P.Cbuf * R * c ^ (-1 : ℝ) * Real.log c = R * (P.Cbuf * (c ^ (-1 : ℝ) * Real.log c)) := by ring
    rw [e]
    nlinarith only [h1]

/-- High-index pair heights (`k > N_split`, Region-II profile) over `D : UpperDatum`. -/
theorem heights_highOf (D : UpperDatum) : ∃ C : ℝ, 0 < C ∧ ∀ P : UpperParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ k : ℕ, Nsplit P.toCutoffParams c < k →
      0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ etaOf D P c k ^ 2 ≤ C * lam c * (k : ℝ) ^ (2 / 3 : ℝ) := by
  have hpi := Real.pi_pos
  have hC1 : 0 < C1c := Real.cosh_pos _
  have hS1 := one_lt_S1c
  set Kr : ℝ := max (√2) (7 * (C1c * π * (S1c + 1)) / 8) with hKr
  have hKr0 : 0 < Kr := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨Kr, hKr0, fun P => ?_⟩
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_boundsOf D.toOuterStripDatum P.toCutoffParams
  obtain ⟨c1r, hc1r, hr⟩ := radiusOf_le D.toOuterStripDatum P.toCutoffParams
  set s0 : ℝ := Real.cosh (π / 2) - 1 - √2 with hs0
  have hs0pos : 0 < s0 := by linarith [one_add_sqrt_two_lt_cosh]
  have hCb := P.one_le_Cbuf
  refine ⟨max (max (max c1q c1r) ((16 * P.Kδ) ^ 2 + 2)) (max (max ((3 * P.Cbuf / s0) ^ 2 + 1) ((2 * P.Cbuf) ^ 2 + 1)) (2 * P.n0 / P.ν0 + 2)), ?_, fun c hc k hk => ?_⟩
  · have := P.Kδ_pos
    refine le_trans ?_ (le_max_of_le_left (le_max_right _ _))
    nlinarith [sq_nonneg (16 * P.Kδ)]
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcq, hcr⟩, hcK⟩, ⟨hcs, hc2⟩, hcn⟩ := hc
  have hK := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hk1 : 1 ≤ k := by omega
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  obtain ⟨hxs, -, -, -⟩ := hq c hcq (k : ℝ) hk1'
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδ1 := delta_le_quarter P.toCutoffParams (by nlinarith [sq_nonneg (8 * P.Kδ), sq_nonneg (16 * P.Kδ)] : (8 * P.Kδ) ^ 2 + 1 ≤ c)
  have hN0 : (P.n0 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have hν := P.ν0_pos
    have h1 : 2 * P.n0 / P.ν0 ≤ c := by linarith
    rw [div_le_iff₀ hν] at h1
    have h2 : P.ν0 * c - 1 < (Nsplit P.toCutoffParams c : ℝ) := by
      unfold Nsplit; exact Nat.sub_one_lt_floor _
    have h3 : (2 : ℝ) ≤ P.n0 := by exact_mod_cast P.two_le_n0
    nlinarith only [h1, h2, h3]
  have hn0N : P.n0 ≤ Nsplit P.toCutoffParams c := by exact_mod_cast hN0
  have hcoshm1 : coshm1Of D P c k = coshm1II P c (chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ)) := by
    unfold coshm1Of
    simp only [show ¬ k ≤ P.n0 by omega, show ¬ k ≤ Nsplit P.toCutoffParams c by omega, ↓reduceIte]
  set x := chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ) with hx
  obtain ⟨hpos, hle⟩ := coshm1II_facts P hc1' hxs hδ0 hδ1
  obtain ⟨-, hRs, hRy⟩ := Rdel_facts hxs hδ0 hδ1
  -- the buffer factor
  have hlog : Real.log c ≤ 2 * √c := by
    have h1 : Real.log (√c) ≤ √c - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hc0)
    have h2 : Real.log (√c) = Real.log c / 2 := by rw [Real.log_sqrt hc0.le]
    linarith
  have hsq : 0 < √c := Real.sqrt_pos.mpr hc0
  have hbuf : c ^ (-1 : ℝ) * Real.log c ≤ 2 / √c := by
    rw [Real.rpow_neg_one, ← div_eq_inv_mul, div_le_div_iff₀ hc0 hsq]
    have hcs' : c = √c * √c := (Real.mul_self_sqrt hc0.le).symm
    nlinarith only [hlog, hsq, hcs']
  have hB0 : 0 ≤ P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) := by
    have : 0 ≤ Real.log c := Real.log_nonneg hc1'.le
    have : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg hc0.le _
    positivity
  have hbuf1 : P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ 1 := by
    have h1 : 2 * P.Cbuf ≤ √c := by apply Real.le_sqrt_of_sq_le; linarith
    have := mul_le_mul_of_nonneg_left hbuf (by linarith : 0 ≤ P.Cbuf)
    have h2 : P.Cbuf * (2 / √c) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hsq]; linarith
    linarith
  have hbuf2 : √2 * (P.Cbuf * (c ^ (-1 : ℝ) * Real.log c)) < s0 := by
    have h1 : 3 * P.Cbuf / s0 < √c := by
      apply Real.lt_sqrt_of_sq_lt; linarith
    rw [div_lt_iff₀ hs0pos] at h1
    have h3 : √2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h4 : P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ P.Cbuf * (2 / √c) :=
      mul_le_mul_of_nonneg_left hbuf (by linarith : 0 ≤ P.Cbuf)
    have h5 : 3 / 2 * (P.Cbuf * (2 / √c)) < s0 := by
      have : 3 / 2 * (P.Cbuf * (2 / √c)) = 3 * P.Cbuf / √c := by field_simp
      rw [this, div_lt_iff₀ hsq]; linarith only [h1]
    have h6 : √2 * (P.Cbuf * (c ^ (-1 : ℝ) * Real.log c)) ≤ 3 / 2 * (P.Cbuf * (2 / √c)) :=
      mul_le_mul h3 h4 hB0 (by norm_num)
    linarith only [h5, h6]
  have heta : etaOf D P c k = etaOfCoshm1 (coshm1II P c x) := by unfold etaOf; rw [hcoshm1]
  rw [hcoshm1, heta]
  have hRle : coshm1II P c x ≤ √2 * (1 + P.Cbuf * (c ^ (-1 : ℝ) * Real.log c)) :=
    hle.trans (mul_le_mul_of_nonneg_right hRs (by linarith))
  refine ⟨hpos, ?_, ?_⟩
  · apply eta_lt_quarter hpos
    have : Real.cosh (π / 2) = 1 + √2 + s0 := by rw [hs0]; ring
    nlinarith only [hRle, hbuf2, this, Real.sqrt_nonneg 2]
  · -- eta^2 ≤ r/(2π²), r ≤ 2R, R ≤ Kr (x - ξ*), x - ξ* ≤ (5/2) λ k^{2/3}
    have h1 := eta_sq_le hpos
    have hr1 : coshm1II P c x ≤ 2 * Rdel (delta P.toCutoffParams c) x := by
      have := mul_le_mul_of_nonneg_left hbuf1 (Rdel_facts hxs hδ0 hδ1).1.le
      nlinarith only [hle, this]
    have hrx0 : 0 < x - xiStar := sub_pos.mpr hxs
    have hRK : Rdel (delta P.toCutoffParams c) x ≤ Kr * (x - xiStar) := by
      by_cases h : x - xiStar ≤ 1
      · have h2 := yOfX_sq_le hxs
        have h3 := Dx_sq_le hxs h
        have : 7 * yOfX x ^ 2 ≤ 7 * (C1c * π * (S1c + 1)) / 8 * (x - xiStar) := by nlinarith only [h2, h3]
        have h4 : 7 * (C1c * π * (S1c + 1)) / 8 * (x - xiStar) ≤ Kr * (x - xiStar) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hrx0.le
        linarith only [hRy, this, h4]
      · push Not at h
        have : √2 ≤ Kr := le_max_left _ _
        nlinarith only [hRs, this, h, hKr0]
    have hrad := hr c hcr (k : ℝ) hk1'
    have hΦ : airySitePhi (k : ℝ) ≤ (k : ℝ) ^ (2 / 3 : ℝ) := by
      unfold airySitePhi
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
    have hrx : x - xiStar ≤ 5 / 2 * lam c * (k : ℝ) ^ (2 / 3 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hΦ (by positivity : (0 : ℝ) ≤ 5 / 2 * lam c)
      linarith only [hrad, this]
    have hkp : 0 < (k : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hπ2 : 9 ≤ π ^ 2 := by nlinarith only [Real.pi_gt_three]
    have hfin : coshm1II P c x ≤ 2 * (Kr * (5 / 2 * lam c * (k : ℝ) ^ (2 / 3 : ℝ))) := by
      have := mul_le_mul_of_nonneg_left hrx hKr0.le
      linarith only [hr1, hRK, this]
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hq : 0 ≤ Kr * (lam c * (k : ℝ) ^ (2 / 3 : ℝ)) := by positivity
    nlinarith only [hfin, hπ2, hq]

/-- High-index pair heights (`k > N_split`), Virasoro instance of `heights_highOf`. -/
theorem heights_high : ∃ C : ℝ, 0 < C ∧ ∀ P : UpperParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ k : ℕ, Nsplit P.toCutoffParams c < k →
      0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ eta P c k ^ 2 ≤ C * lam c * (k : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC, h⟩ := heights_highOf virasoroUpperDatum
  refine ⟨C, hC, fun P => ?_⟩
  obtain ⟨c1, hc1, hP⟩ := h P
  refine ⟨max c1 (2 * P.n0 / P.ν0 + 2), hc1.trans (le_max_left _ _), fun c hc k hk => ?_⟩
  have hN0 : (P.n0 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have hν := P.ν0_pos
    have h1 : 2 * P.n0 / P.ν0 ≤ c := by linarith [(le_max_right c1 _).trans hc]
    rw [div_le_iff₀ hν] at h1
    have h2 : P.ν0 * c - 1 < (Nsplit P.toCutoffParams c : ℝ) := by
      unfold Nsplit; exact Nat.sub_one_lt_floor _
    have h3 : (2 : ℝ) ≤ P.n0 := by exact_mod_cast P.two_le_n0
    nlinarith only [h1, h2, h3]
  have hn0N : P.n0 ≤ Nsplit P.toCutoffParams c := by exact_mod_cast hN0
  have h1 : ¬ k ≤ P.n0 := by omega
  have h2 : ¬ k ≤ Nsplit P.toCutoffParams c := by omega
  rw [← coshm1Of_virasoro_high P c h1 h2, ← etaOf_virasoro_high P c h1 h2]
  exact hP c ((le_max_left _ _).trans hc) k hk

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.heights_highOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms heights_highOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.heights_lowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms heights_lowOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.eps_of_etaOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eps_of_etaOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.heights_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms heights_high

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.heights_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms heights_low

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.eps_of_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eps_of_eta

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.invMc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms invMc_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
