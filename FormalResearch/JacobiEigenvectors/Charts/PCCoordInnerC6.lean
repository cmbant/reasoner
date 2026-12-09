module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Setting.JacobiFamily
public import FormalResearch.JacobiEigenvectors.Charts.SoftParabolicCylinder
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordAnalytic
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordMoserCn
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordMorseC8
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordOuter
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordInner

/-!
# `C^6` Inner Moser + Morse stage for the soft-edge parabolic-cylinder coordinate

Upgrades `SoftPCInner` / `build_soft_pc_inner` (`Charts/PCCoordInner.lean`) from `C^3` to
full `JointC ... 6` regularity from `PrincipalReg F K 11`, using `exists_morse_pc_data_C8`
(`Charts/PCCoordMorseC8.lean`) and `exists_moser_pc_coord_JointC` at order `n = 6`
(`Charts/PCCoordMoserCn.lean`). Also exports the well-region dispersion identity directly
in the physical coordinate `x` so `SoftPCCoordC6.disp` follows immediately.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

/-- Packaged `C^6` inner Morse + Moser data for `SoftPCCoordC6`. -/
structure SoftPCInnerC6 {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    (K : Set Par) (η : ℝ) (uc : Par → ℝ) where
  huc_cont : ContinuousOn uc K
  hhi_cont : ContinuousOn F.bandHi K
  r_u : ℝ
  R : ℝ
  R1 : ℝ
  α1 : ℝ
  δ0 : ℝ
  x_in : ℝ
  z_lo : ℝ
  m_hi : ℝ
  e_lo : ℝ
  c_t : ℝ
  c_in : ℝ
  cZ : ℝ
  cmu0 : ℝ
  Cmu0 : ℝ
  γ_gap : ℝ
  t : Par → ℝ → ℝ
  x_of_t : Par → ℝ → ℝ
  ζ_t : Par → ℝ → ℝ → ℝ
  μ₀_loc : Par → ℝ → ℝ
  ζ_in : Par → ℝ → ℝ → ℝ
  hr_u_pos : 0 < r_u
  hr_u_le : r_u ≤ η / 4
  hR_pos : 0 < R
  hR1_pos : 0 < R1
  hR1_le : R1 ≤ R
  hα1_pos : 0 < α1
  h8α1 : 8 * α1 ≤ R1 ^ 2
  hδ0_pos : 0 < δ0
  hδ0_e : δ0 ≤ 2 * Real.sqrt e_lo
  hδ0_α1 : δ0 ≤ α1
  hδ0_gap : δ0 ≤ γ_gap / 2
  hδ0_ct : δ0 ≤ (c_t * (x_in / 2)) ^ 2 / 2
  hδ0_z : cZ * δ0 ≤ z_lo
  hδ0_small : 2 * cZ ^ 2 * Cmu0 * δ0 ≤ cmu0 ^ 2
  hδ0_4m : 4 * m_hi ≤ z_lo ^ 2 / 2
  hx_in_pos : 0 < x_in
  hx_in_ru : x_in ≤ r_u / 2
  hx_in_η : x_in ≤ η / 8
  hz_lo_pos : 0 < z_lo
  hm_hi_nn : 0 ≤ m_hi
  he_lo_pos : 0 < e_lo
  hc_t_pos : 0 < c_t
  hc_in_pos : 0 < c_in
  hcZ_pos : 0 < cZ
  hcmu0_pos : 0 < cmu0
  hCmu0_ge : cmu0 ≤ Cmu0
  hγ_gap_pos : 0 < γ_gap
  hE0_lb : ∀ μ ∈ K, ∀ x ∈ Icc (-2 * η) (2 * η), e_lo ≤ E0 F.L (F.G 0 μ) (uc μ + x)
  ht_J : JointC K (-r_u) r_u 9 t
  ht_zero : ∀ μ ∈ K, t μ 0 = 0
  ht'_lb : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, c_t ≤ derivWithin (t μ) (Icc (-r_u) r_u) x
  ht_sq : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, F.bandHi μ - fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x) = t μ x ^ 2
  hx_J : JointC K (-R) R 9 x_of_t
  hx_zero : ∀ μ ∈ K, x_of_t μ 0 = 0
  hx_inv : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, x_of_t μ τ ∈ Ioo (-r_u) r_u ∧ t μ (x_of_t μ τ) = τ
  hx'_pos : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, 0 < derivWithin (x_of_t μ) (Icc (-R) R) τ
  hμ0_formula : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0,
    μ₀_loc μ α = -(α / 2) * wtObs 3 R 8
      (fun τ => -(derivWithin (x_of_t μ) (Icc (-R) R) τ *
        (E0 F.L (F.G 0 μ) (uc μ + x_of_t μ τ)) ^ (-(1 / 4 : ℝ)) *
        pcA ((τ ^ 2 - α) / Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x_of_t μ τ))))) α
  hμ0_zero : ∀ μ ∈ K, μ₀_loc μ 0 = 0
  hμ0_cd : ∀ μ ∈ K, ContDiffOn ℝ 1 (μ₀_loc μ) (Icc (-α1) α1)
  hμ0_slope_lo : ∀ μ ∈ K, ∀ α ∈ Icc (-α1) α1, cmu0 ≤ derivWithin (μ₀_loc μ) (Icc (-α1) α1) α
  hμ0_slope_hi : ∀ μ ∈ K, ∀ α ∈ Icc (-α1) α1, derivWithin (μ₀_loc μ) (Icc (-α1) α1) α ≤ Cmu0
  hμ0_cont : ContinuousOn (fun p : Par × ℝ => μ₀_loc p.1 p.2) (K ×ˢ Icc (-α1) α1)
  hμ0_in_m : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, μ₀_loc μ α ∈ Icc (-m_hi) m_hi
  hζt_J : JointC (K ×ˢ Icc (-α1) α1) (-R1) R1 6 (fun p τ => ζ_t p.1 p.2 τ)
  hζt_alpha : ∀ μ ∈ K, ∀ α ∈ Icc (-α1) α1, |ζ_t μ α 0| ≤ cZ * |α|
  hζt_sign : ∀ μ ∈ K, ∀ α ∈ Icc (-α1) α1, ∀ τ ∈ Icc (-R1) R1,
    0 ≤ (ζ_t μ α τ ^ 2 - 4 * μ₀_loc μ α) * (τ ^ 2 - α) ∧
    (ζ_t μ α τ ^ 2 = 4 * μ₀_loc μ α ↔ τ ^ 2 = α)
  hζt_turn : ∀ μ ∈ K, ∀ α ∈ Icc 0 α1,
    ζ_t μ α (Real.sqrt α) = 2 * Real.sqrt (μ₀_loc μ α) ∧
    ζ_t μ α (-Real.sqrt α) = -2 * Real.sqrt (μ₀_loc μ α)
  ht_maps_R1 : ∀ μ ∈ K, ∀ x ∈ Icc (-x_in) x_in, t μ x ∈ Icc (-R1) R1
  hζin_eq : ∀ μ α x, ζ_in μ α x = ζ_t μ α (t μ x)
  hζin_J : JointC (K ×ˢ Icc (-α1) α1) (-x_in) x_in 6 (fun p x => ζ_in p.1 p.2 x)
  hζin_slope_lo : ∀ μ ∈ K, ∀ α ∈ Icc (-α1) α1, ∀ x ∈ Icc (-x_in) x_in,
    c_in ≤ derivWithin (ζ_in μ α) (Icc (-x_in) x_in) x
  hζin_pos_R : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ∀ x ∈ Icc (x_in / 2) x_in, z_lo ≤ ζ_in μ α x
  hζin_neg_L : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ∀ x ∈ Icc (-x_in) (-x_in / 2), ζ_in μ α x ≤ -z_lo
  hgap : ∀ μ ∈ K, ∀ u ∈ Icc 0 F.L, x_in / 2 ≤ |u - uc μ| →
    fPlus F.L (F.G 0 μ) (F.B 0 μ) u ≤ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) - γ_gap
  hζin_disp_ge : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ∀ x ∈ Icc (-x_in) x_in, α ≤ t μ x ^ 2 →
    4 * μ₀_loc μ α ≤ ζ_in μ α x ^ 2 ∧
    1 ≤ (F.bandHi μ - α - F.B 0 μ (uc μ + x)) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))) ∧
    (1 / 2 : ℝ) * Real.sqrt (ζ_in μ α x ^ 2 - 4 * μ₀_loc μ α) *
      derivWithin (ζ_in μ α) (Icc (-x_in) x_in) x =
      arccoshR ((F.bandHi μ - α - F.B 0 μ (uc μ + x)) /
        (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))))
  hζin_disp_le : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ∀ x ∈ Icc (-x_in) x_in, t μ x ^ 2 ≤ α →
    ζ_in μ α x ^ 2 ≤ 4 * μ₀_loc μ α ∧
    -1 < (F.bandHi μ - α - F.B 0 μ (uc μ + x)) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))) ∧
    (F.bandHi μ - α - F.B 0 μ (uc μ + x)) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))) ≤ 1 ∧
    (1 / 2 : ℝ) * Real.sqrt (4 * μ₀_loc μ α - ζ_in μ α x ^ 2) *
      derivWithin (ζ_in μ α) (Icc (-x_in) x_in) x =
      Real.arccos ((F.bandHi μ - α - F.B 0 μ (uc μ + x)) /
        (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))))
  ht2_ge_overlap : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ∀ x ∈ Icc (-x_in) x_in,
    x_in / 2 ≤ |x| → α ≤ t μ x ^ 2
  hζt_well_moser : ∀ μ ∈ K, ∀ α ∈ Icc 0 δ0, ∀ τ ∈ Icc (-Real.sqrt α) (Real.sqrt α),
    (1 / 2 : ℝ) * Real.sqrt (4 * μ₀_loc μ α - ζ_t μ α τ ^ 2) *
      derivWithin (ζ_t μ α) (Icc (-R1) R1) τ =
      Real.arccos ((F.bandHi μ - α - F.B 0 μ (uc μ + x_of_t μ τ)) /
        (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x_of_t μ τ)))) *
        derivWithin (x_of_t μ) (Icc (-R1) R1) τ

private lemma wtObs_congr_on {lam R : ℝ} {q : ℕ} {f g : ℝ → ℝ} {α : ℝ}
    (hR : 0 < R) (hα : α ≤ R ^ 2 / 4) (heq : EqOn f g (Icc (-R) R)) :
    wtObs lam R q f α = wtObs lam R q g α := by
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  unfold wtObs
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDerivWithin_congr heq h0]
  · unfold wtObsR
    split_ifs with hαp
    · unfold wtMean
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hy : Real.sqrt α * Real.cos θ ∈ Icc (-R) R := by
        have hsq : Real.sqrt α ≤ R / 2 := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ R / 2)]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hc := Real.abs_cos_le_one θ
        have habs : |Real.sqrt α * Real.cos θ| ≤ R := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          nlinarith [Real.sqrt_nonneg α, hR]
        exact abs_le.mp habs
      congr 1
      unfold taylorRemAtZero taylorPolyAtZero
      rw [heq hy]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [iteratedDerivWithin_congr heq h0]
    · rfl

/-- Constructs the `C^6` `SoftPCInnerC6` package from `HypOn F K` and `PrincipalReg F K 11`. -/
lemma build_soft_pc_inner_C6 {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hR : PrincipalReg F K 11)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (hucη : ∀ μ ∈ K, 0 < uc μ - 2 * η ∧ uc μ + 2 * η < F.L) :
    Nonempty (SoftPCInnerC6 F K η uc) := by
  have hR2 : PrincipalReg F K 2 :=
    ⟨⟨fun μ hμ => (hR.1.1 μ hμ).of_le (by norm_num), fun i hi => hR.1.2 i (by omega)⟩,
     ⟨fun μ hμ => (hR.2.1 μ hμ).of_le (by norm_num), fun i hi => hR.2.2 i (by omega)⟩⟩
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  have hhi_cont : ContinuousOn F.bandHi K := continuousOn_bandHi_of_uc F hR2 uc huc_cont huc_spec
  have ⟨gstar, hHg⟩ := hH
  -- Step 1: `C^9`/`C^8` Morse coordinate `t`, inverse `x_of_t`, and smooth factor `Kf, Kα`
  obtain ⟨r_u, R, δ_K, k_lo, c_t, e_lo, t, x_of_t, Kf, Kα,
      hr_u_pos, hr_u_le, hR_pos, hδ_K_pos, hk_lo_pos, hc_t_pos, he_lo_pos,
      hE0_lb, ht_J, ht_zero, ht'_lb, ht_sq, hx_J, hx_zero, hx_inv, hx'_pos,
      hKf_J, hKα_J, hKf_lb, hKf_dα, hKf0_dα, hdisp_t, hKf_eq⟩ :=
    exists_morse_pc_data_C8 F hK hH hR hη uc huc_spec hucη
  -- Step 2: Uniform `C^8` bounds on `Kf, Kα` and `C^6` Moser coordinate `ζ_t, μ₀_loc`
  obtain ⟨MK, hMK_nn, hKf_bd⟩ := hKf_J.exists_uniform_bound (hK.prod isCompact_Icc) (by linarith)
  obtain ⟨MKα, hMKα_nn, hKα_bd⟩ := hKα_J.exists_uniform_bound (hK.prod isCompact_Icc) (by linarith)
  set α0 := min δ_K (R ^ 2 / 4)
  have hα0_pos : 0 < α0 := lt_min hδ_K_pos (by positivity)
  have hα0_le : α0 ≤ δ_K := min_le_left _ _
  have h4α0 : 4 * α0 ≤ R ^ 2 := by have := min_le_right δ_K (R ^ 2 / 4); linarith
  have hsubα0 : Icc (-α0) α0 ⊆ Icc (-δ_K) δ_K := Icc_subset_Icc (by linarith) hα0_le
  have hprod_sub : K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R) R ⊆ K ×ˢ Icc (-δ_K) δ_K ×ˢ Icc (-R) R :=
    prod_mono Subset.rfl (prod_mono hsubα0 Subset.rfl)
  have hprod2_sub : K ×ˢ Icc (-α0) α0 ⊆ K ×ˢ Icc (-δ_K) δ_K := prod_mono Subset.rfl hsubα0
  have hKf_J0 : JointC (K ×ˢ Icc (-α0) α0) (-R) R (6 + 2) (fun p τ => Kf p.1 p.2 τ) :=
    hKf_J.comp_param continuousOn_id (fun p hp => hprod2_sub hp)
  obtain ⟨R1, α1, c_lo, C_ζ, C_Z_m, C_μ, C_μ', μ₀_loc, ζ_t,
      hR1_pos, hR1_le, hα1_pos, hα1_le, h8α1, hc_lo_pos, _, hC_Z_pos, _, _,
      hμ0_zero, hμ0_cd, _, hμ0_slope_lo, hμ0_bd, hμ0_cont,
      hζt_J, hζt_slope_lo, _, hζt_alpha, hζt_moser, hζt_sign, hζt_turn, hμ0_eq⟩ :=
    exists_moser_pc_coord_JointC hK hR_pos hα0_pos hk_lo_pos hMK_nn hMKα_nn h4α0 (n := 6) (by omega)
      (fun μ hμ α hα τ hτ => hKf_lb μ hμ α (hsubα0 hα) τ hτ)
      hKf_J0
      (fun μ hμ α hα j hj τ hτ => hKf_bd (μ, α) ⟨hμ, hsubα0 hα⟩ j hj τ hτ)
      (fun μ hμ α hα => hKα_J.1 (μ, α) ⟨hμ, hsubα0 hα⟩)
      (fun μ hμ α hα j hj τ hτ => hKα_bd (μ, α) ⟨hμ, hsubα0 hα⟩ j hj τ hτ)
      ((hKα_J.continuousOn.comp
        (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)).continuousOn
          (s := K ×ˢ Icc (-δ_K) δ_K ×ˢ Icc (-R) R))
        (fun p hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)).mono hprod_sub)
      (fun μ hμ α hα τ hτ => (hKf_dα μ hμ τ hτ α (hsubα0 hα)).mono hsubα0)
      (fun μ hμ j hj α hα => (hKf0_dα μ hμ j hj α (hsubα0 hα)).mono hsubα0)
      (fun j hj => ((hKα_J.2 j hj.le).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp, by linarith, by linarith⟩)).mono hprod2_sub)
  -- Step 3: Inner `C^6` coordinate `ζ_in(μ, α, x) = ζ_t(μ, α, t(μ, x))` on `Icc (-x_in) x_in`
  obtain ⟨Mt0, _, ht_bd0⟩ := (ht_J.of_le (by omega : 3 ≤ 9)).exists_uniform_bound hK (by linarith)
  set Mt := Mt0 + 1
  have hMt_pos : 0 < Mt := by positivity
  set x_in := min (r_u / 2) (R1 / (2 * Mt))
  have hx_in_pos : 0 < x_in := lt_min (by positivity) (by positivity)
  have hx_in_ru : x_in ≤ r_u / 2 := min_le_left _ _
  have hx_in_η : x_in ≤ η / 8 := by linarith [hx_in_ru, hr_u_le]
  have hx_in_R1 : Mt * x_in ≤ R1 / 2 := by
    have h1 : x_in ≤ R1 / (2 * Mt) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hMt_pos.le
    field_simp [hMt_pos.ne'] at h2; linarith
  have ht_maps_R1 : ∀ μ ∈ K, ∀ x ∈ Icc (-x_in) x_in, t μ x ∈ Icc (-R1) R1 := by
    intro μ hμ x hx
    have hlip := lipschitzOnWith_Icc_of_hasDerivWithinAt_le hMt_pos.le
      (fun y hy => (((ht_J.1 μ hμ).of_le (by norm_num)).differentiableOn one_ne_zero y hy).hasDerivWithinAt)
      (fun y hy => by
        have := ht_bd0 μ hμ 1 (by omega) y hy
        rw [iteratedDerivWithin_one] at this; dsimp only [Mt]; linarith)
    have hdist := hlip.dist_le_mul x ⟨by linarith [hx.1, hx_in_ru], by linarith [hx.2, hx_in_ru]⟩
      0 ⟨by linarith, by linarith⟩
    rw [ht_zero μ hμ, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hdist
    have hle : |t μ x| ≤ R1 / 2 := hdist.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr hx) hMt_pos.le).trans hx_in_R1)
    have habs := abs_le.mp hle
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  set ζ_in : Par → ℝ → ℝ → ℝ := fun μ α x => ζ_t μ α (t μ x)
  have ht_J6_xin : JointC (K ×ˢ Icc (-α1) α1) (-x_in) x_in 6 (fun p x => t p.1 x) :=
    ((ht_J.of_le (by omega : 6 ≤ 9)).subinterval (by linarith : -x_in < x_in)
      (by linarith [hx_in_ru]) (by linarith [hx_in_ru])).lift_fst
  have hζin_J : JointC (K ×ˢ Icc (-α1) α1) (-x_in) x_in 6 (fun p x => ζ_in p.1 p.2 x) :=
    hζt_J.comp (by linarith : -x_in < x_in) (by linarith : -R1 < R1) ht_J6_xin
      (fun p hp x hx => ht_maps_R1 p.1 hp.1 x hx)
  have hζin_d : ∀ μ ∈ K, ∀ α ∈ Icc (-α1) α1, ∀ x ∈ Icc (-x_in) x_in,
      derivWithin (ζ_in μ α) (Icc (-x_in) x_in) x =
        derivWithin (ζ_t μ α) (Icc (-R1) R1) (t μ x) * derivWithin (t μ) (Icc (-r_u) r_u) x := by
    intro μ hμ α hα x hx
    have hsub_ru : Icc (-x_in) x_in ⊆ Icc (-r_u) r_u := Icc_subset_Icc (by linarith) (by linarith)
    have hfd : HasDerivWithinAt (ζ_t μ α) (derivWithin (ζ_t μ α) (Icc (-R1) R1) (t μ x)) (Icc (-R1) R1) (t μ x) :=
      (((hζt_J.1 (μ, α) ⟨hμ, hα⟩).of_le (by norm_num)).differentiableOn one_ne_zero _ (ht_maps_R1 μ hμ x hx)).hasDerivWithinAt
    have hgd : HasDerivWithinAt (t μ) (derivWithin (t μ) (Icc (-r_u) r_u) x) (Icc (-x_in) x_in) x :=
      ((((ht_J.1 μ hμ).of_le (by norm_num)).differentiableOn one_ne_zero x (hsub_ru hx)).hasDerivWithinAt).mono hsub_ru
    exact (hfd.comp x hgd (ht_maps_R1 μ hμ)).derivWithin (uniqueDiffOn_Icc (by linarith) x hx)
  set c_in := c_lo * c_t
  have hc_in_pos : 0 < c_in := mul_pos hc_lo_pos hc_t_pos
  have hζin_slope_lo : ∀ μ ∈ K, ∀ α ∈ Icc (-α1) α1, ∀ x ∈ Icc (-x_in) x_in,
      c_in ≤ derivWithin (ζ_in μ α) (Icc (-x_in) x_in) x := by
    intro μ hμ α hα x hx
    rw [hζin_d μ hμ α hα x hx]
    have hxru : x ∈ Icc (-r_u) r_u := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact mul_le_mul (hζt_slope_lo μ hμ α hα _ (ht_maps_R1 μ hμ x hx)) (ht'_lb μ hμ x hxru) hc_t_pos.le
      (hc_lo_pos.le.trans (hζt_slope_lo μ hμ α hα _ (ht_maps_R1 μ hμ x hx)))
  -- Step 4: Uniform gap `γ_gap > 0` for `f_+` outside `|u - uc μ| < x_in / 2`
  have hfP_cont_0L : ContinuousOn (fun p : Par × ℝ => fPlus F.L (F.G 0 p.1) (F.B 0 p.1) p.2) (K ×ˢ Icc 0 F.L) := by
    have hG0c : ContinuousOn (fun p : Par × ℝ => F.G 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
      simpa only [iteratedDerivWithin_zero] using hR.1.2 0 (Nat.zero_le 11)
    have hB0c : ContinuousOn (fun p : Par × ℝ => F.B 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
      simpa only [iteratedDerivWithin_zero] using hR.2.2 0 (Nat.zero_le 11)
    have hEc : ContinuousOn (fun p : Par × ℝ => E0 F.L (F.G 0 p.1) p.2) (K ×ˢ Icc 0 F.L) :=
      (continuousOn_snd.mul (continuousOn_const.sub continuousOn_snd)).mul hG0c
    exact hB0c.add (continuousOn_const.mul hEc.sqrt)
  obtain ⟨γ_gap, hγ_gap_pos, hgap⟩ := SoftUnif.gap_unif (f := fun μ u => fPlus F.L (F.G 0 μ) (F.B 0 μ) u)
    hK hfP_cont_0L huc_cont
    (fun μ hμ => ⟨(huc_spec μ hμ).1.le, (huc_spec μ hμ).2.1.le⟩)
    (fun μ hμ u hu hle => by
      obtain ⟨uc', _, _, huniq, _⟩ := (hHg μ hμ).H3p
      have huc_eq : uc μ = uc' := (huniq (uc μ) ⟨(huc_spec μ hμ).1.le, (huc_spec μ hμ).2.1.le⟩).mp (huc_spec μ hμ).2.2
      have hbd : BddAbove (fPlus F.L (F.G 0 μ) (F.B 0 μ) '' Icc 0 F.L) :=
        (isCompact_Icc.image_of_continuousOn
          (hfP_cont_0L.comp (continuousOn_const.prodMk continuousOn_id) (fun v hv => ⟨hμ, hv⟩))).bddAbove
      have hle2 : fPlus F.L (F.G 0 μ) (F.B 0 μ) u ≤ F.bandHi μ := le_csSup hbd ⟨u, hu, rfl⟩
      rw [(huc_spec μ hμ).2.2] at hle
      exact ((huniq u hu).mp (le_antisymm hle2 hle)).trans huc_eq.symm) (half_pos hx_in_pos)
  -- Step 5: Choose shrunk `δ0 > 0` satisfying all smallness constraints
  set cmu0 := k_lo / 4
  set Cmu0 := max cmu0 C_μ'
  set cZ := C_Z_m
  have hcmu0_pos : 0 < cmu0 := by positivity
  have hCmu0_ge : cmu0 ≤ Cmu0 := le_max_left _ _
  have hCmu0_pos : 0 < Cmu0 := lt_of_lt_of_le hcmu0_pos hCmu0_ge
  set z_lo := c_in * x_in / 4
  have hz_lo_pos : 0 < z_lo := by positivity
  set δ0 := min (2 * Real.sqrt e_lo)
    (min α1 (min (γ_gap / 2) (min ((c_t * (x_in / 2)) ^ 2 / 2)
      (min (z_lo / cZ) (min (z_lo ^ 2 / (8 * Cmu0)) (cmu0 ^ 2 / (2 * cZ ^ 2 * Cmu0)))))))
  have hδ0_pos : 0 < δ0 := by
    refine lt_min (by positivity) (lt_min hα1_pos (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have hδ0_e : δ0 ≤ 2 * Real.sqrt e_lo := min_le_left _ _
  have hδ0_rest := min_le_right (2 * Real.sqrt e_lo)
    (min α1 (min (γ_gap / 2) (min ((c_t * (x_in / 2)) ^ 2 / 2)
      (min (z_lo / cZ) (min (z_lo ^ 2 / (8 * Cmu0)) (cmu0 ^ 2 / (2 * cZ ^ 2 * Cmu0)))))))
  have hδ0_α1 : δ0 ≤ α1 := hδ0_rest.trans (min_le_left _ _)
  have hδ0_gap : δ0 ≤ γ_gap / 2 := hδ0_rest.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ0_ct : δ0 ≤ (c_t * (x_in / 2)) ^ 2 / 2 :=
    hδ0_rest.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ0_z : cZ * δ0 ≤ z_lo := by
    have h1 : δ0 ≤ z_lo / cZ :=
      hδ0_rest.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    exact (le_div_iff₀' hC_Z_pos).mp h1
  have hδ0_small : 2 * cZ ^ 2 * Cmu0 * δ0 ≤ cmu0 ^ 2 := by
    have h1 : δ0 ≤ cmu0 ^ 2 / (2 * cZ ^ 2 * Cmu0) :=
      hδ0_rest.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))
    exact (le_div_iff₀' (by positivity)).mp h1
  have hsubδ0 : Icc (-δ0) δ0 ⊆ Icc (-α1) α1 := Icc_subset_Icc (by linarith) hδ0_α1
  have hμ0_lip_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, |μ₀_loc μ α| ≤ Cmu0 * |α| := by
    intro μ hμ α hα
    have hlip := lipschitzOnWith_Icc_of_hasDerivWithinAt_le hCmu0_pos.le
      (fun β hβ => ((hμ0_cd μ hμ).differentiableOn one_ne_zero β hβ).hasDerivWithinAt)
      (fun β hβ => (hμ0_bd μ hμ β hβ).2.trans (le_max_right _ _))
    have hdist := hlip.dist_le_mul α (hsubδ0 hα) 0 ⟨by linarith, by linarith⟩
    rw [hμ0_zero μ hμ, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hdist
    exact hdist
  set m_hi := Cmu0 * δ0
  have hδ0_4m : 4 * m_hi ≤ z_lo ^ 2 / 2 := by
    have h1 : δ0 ≤ z_lo ^ 2 / (8 * Cmu0) :=
      hδ0_rest.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
    have h2 : 8 * Cmu0 * δ0 ≤ z_lo ^ 2 := (le_div_iff₀' (by positivity)).mp h1
    dsimp only [m_hi]; linarith
  have hm_hi_nn : 0 ≤ m_hi := by positivity
  have hμ0_in_m : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, μ₀_loc μ α ∈ Icc (-m_hi) m_hi := fun μ hμ α hα =>
    abs_le.mp ((hμ0_lip_bd μ hμ α hα).trans (mul_le_mul_of_nonneg_left (abs_le.mpr hα) hCmu0_pos.le))
  have hζin_diff : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ∀ x₁ ∈ Icc (-x_in) x_in, ∀ x₂ ∈ Icc (-x_in) x_in, x₁ ≤ x₂ →
      c_in * (x₂ - x₁) ≤ ζ_in μ α x₂ - ζ_in μ α x₁ := by
    intro μ hμ α hα x₁ hx₁ x₂ hx₂ hle
    rcases hle.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (ζ_in μ α) (derivWithin (ζ_in μ α) (Icc (-x_in) x_in)) hlt
      ((hζin_J.1 (μ, α) ⟨hμ, hsubδ0 hα⟩).continuousOn.mono (Icc_subset_Icc hx₁.1 hx₂.2))
      (fun z hz => (((hζin_J.1 (μ, α) ⟨hμ, hsubδ0 hα⟩).of_le (by norm_num)).differentiableOn one_ne_zero z
        ⟨(lt_of_le_of_lt hx₁.1 hz.1).le, (lt_of_lt_of_le hz.2 hx₂.2).le⟩).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt hx₁.1 hz.1) (lt_of_lt_of_le hz.2 hx₂.2)))
    have hlb : c_in ≤ derivWithin (ζ_in μ α) (Icc (-x_in) x_in) ξ :=
      hζin_slope_lo μ hμ α (hsubδ0 hα) ξ ⟨(lt_of_le_of_lt hx₁.1 hξ.1).le, (lt_of_lt_of_le hξ.2 hx₂.2).le⟩
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv; nlinarith only [hmv, hlb, hlt]
  have hζin_pos_R : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ∀ x ∈ Icc (x_in / 2) x_in, z_lo ≤ ζ_in μ α x := by
    intro μ hμ α hα x hx
    have h1 := hζin_diff μ hμ α hα 0 ⟨by linarith, by linarith⟩ x ⟨by linarith [hx.1], hx.2⟩ (by linarith [hx.1])
    have h0 : |ζ_in μ α 0| ≤ z_lo := by
      change |ζ_t μ α (t μ 0)| ≤ z_lo; rw [ht_zero μ hμ]
      exact (hζt_alpha μ hμ α (hsubδ0 hα)).trans
        ((mul_le_mul_of_nonneg_left (abs_le.mpr hα) hC_Z_pos.le).trans hδ0_z)
    have habs := abs_le.mp h0
    dsimp only [z_lo] at habs ⊢; nlinarith only [h1, habs.1, hx.1, hc_in_pos]
  have hζin_neg_L : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ∀ x ∈ Icc (-x_in) (-x_in / 2), ζ_in μ α x ≤ -z_lo := by
    intro μ hμ α hα x hx
    have h1 := hζin_diff μ hμ α hα x ⟨hx.1, by linarith [hx.2]⟩ 0 ⟨by linarith, by linarith⟩ (by linarith [hx.2])
    have h0 : |ζ_in μ α 0| ≤ z_lo := by
      change |ζ_t μ α (t μ 0)| ≤ z_lo; rw [ht_zero μ hμ]
      exact (hζt_alpha μ hμ α (hsubδ0 hα)).trans
        ((mul_le_mul_of_nonneg_left (abs_le.mpr hα) hC_Z_pos.le).trans hδ0_z)
    have habs := abs_le.mp h0
    dsimp only [z_lo] at habs ⊢; nlinarith only [h1, habs.2, hx.2, hc_in_pos]
  have ht2_ge_overlap : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ∀ x ∈ Icc (-x_in) x_in,
      x_in / 2 ≤ |x| → α ≤ t μ x ^ 2 := by
    intro μ hμ α hα x hx hxabs
    have hxru : x ∈ Icc (-r_u) r_u := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hdiff : ∀ a ∈ Icc (-r_u) r_u, ∀ b ∈ Icc (-r_u) r_u, a ≤ b → c_t * (b - a) ≤ t μ b - t μ a := by
      intro a ha b hb hab
      rcases hab.eq_or_lt with rfl | hlt
      · simp
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (t μ) (derivWithin (t μ) (Icc (-r_u) r_u)) hlt
        ((ht_J.1 μ hμ).continuousOn.mono (Icc_subset_Icc ha.1 hb.2))
        (fun z hz => (((ht_J.1 μ hμ).of_le (by norm_num)).differentiableOn one_ne_zero z
          ⟨(lt_of_le_of_lt ha.1 hz.1).le, (lt_of_lt_of_le hz.2 hb.2).le⟩).hasDerivWithinAt.hasDerivAt
            (Icc_mem_nhds (lt_of_le_of_lt ha.1 hz.1) (lt_of_lt_of_le hz.2 hb.2)))
      have hlb : c_t ≤ derivWithin (t μ) (Icc (-r_u) r_u) ξ :=
        ht'_lb μ hμ ξ ⟨(lt_of_le_of_lt ha.1 hξ.1).le, (lt_of_lt_of_le hξ.2 hb.2).le⟩
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv; nlinarith only [hmv, hlb, hlt]
    have ht_abs : c_t * (x_in / 2) ≤ |t μ x| := by
      rcases le_total 0 x with h0x | hx0
      · have h1 := hdiff 0 ⟨by linarith, by linarith⟩ x hxru h0x
        rw [ht_zero μ hμ, sub_zero, sub_zero] at h1
        rw [abs_of_nonneg (by nlinarith only [h1, h0x, hc_t_pos])]
        rw [abs_of_nonneg h0x] at hxabs; nlinarith only [h1, hxabs, hc_t_pos]
      · have h1 := hdiff x hxru 0 ⟨by linarith, by linarith⟩ hx0
        rw [ht_zero μ hμ, zero_sub, zero_sub] at h1
        rw [abs_of_nonpos (by nlinarith only [h1, hx0, hc_t_pos])]
        rw [abs_of_nonpos hx0] at hxabs; nlinarith only [h1, hxabs, hc_t_pos]
    have hsq : (c_t * (x_in / 2)) ^ 2 ≤ t μ x ^ 2 := by
      rw [← sq_abs (t μ x)]; exact pow_le_pow_left₀ (by positivity) ht_abs 2
    linarith [hα.2, hδ0_ct]
  have hxot_eq_all : ∀ μ ∈ K, ∀ x ∈ Icc (-x_in) x_in, x_of_t μ (t μ x) = x ∧
      derivWithin (x_of_t μ) (Icc (-R) R) (t μ x) * derivWithin (t μ) (Icc (-r_u) r_u) x = 1 := by
    intro μ hμ x hx
    have hxru : x ∈ Icc (-r_u) r_u := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have htR1 : t μ x ∈ Icc (-R1) R1 := ht_maps_R1 μ hμ x hx
    have htR : t μ x ∈ Icc (-R) R := ⟨by linarith [htR1.1, hR1_le], htR1.2.trans hR1_le⟩
    have hxot_eq : x_of_t μ (t μ x) = x := by
      have hstrict : StrictMonoOn (t μ) (Icc (-r_u) r_u) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) (ht_J.1 μ hμ).continuousOn (fun z hz => by
          rw [interior_Icc] at hz
          rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)]
          exact lt_of_lt_of_le hc_t_pos (ht'_lb μ hμ z ⟨hz.1.le, hz.2.le⟩))
      have hm := (hx_inv μ hμ (t μ x) htR).1
      exact hstrict.injOn ⟨hm.1.le, hm.2.le⟩ hxru (hx_inv μ hμ (t μ x) htR).2
    refine ⟨hxot_eq, ?_⟩
    have htd : HasDerivWithinAt (t μ) (derivWithin (t μ) (Icc (-r_u) r_u) x) (Icc (-r_u) r_u) x :=
      (((ht_J.1 μ hμ).of_le (by norm_num)).differentiableOn one_ne_zero x hxru).hasDerivWithinAt
    rw [← hxot_eq] at htd
    have hxtd : HasDerivWithinAt (x_of_t μ) (derivWithin (x_of_t μ) (Icc (-R) R) (t μ x)) (Icc (-R) R) (t μ x) :=
      (((hx_J.1 μ hμ).of_le (by norm_num)).differentiableOn one_ne_zero _ htR).hasDerivWithinAt
    have hcomp := htd.comp (t μ x) hxtd (fun τ hτ => ⟨(hx_inv μ hμ τ hτ).1.1.le, (hx_inv μ hμ τ hτ).1.2.le⟩)
    have heq : EqOn (t μ ∘ x_of_t μ) id (Icc (-R) R) := fun τ hτ => (hx_inv μ hμ τ hτ).2
    have h1 := (hcomp.congr heq.symm (heq htR).symm).derivWithin (uniqueDiffOn_Icc (by linarith) (t μ x) htR)
    rw [hxot_eq] at h1
    have h2 := (hasDerivWithinAt_id (t μ x) (Icc (-R) R)).derivWithin (uniqueDiffOn_Icc (by linarith) (t μ x) htR)
    linarith
  have hζin_disp_ge : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ∀ x ∈ Icc (-x_in) x_in, α ≤ t μ x ^ 2 →
      4 * μ₀_loc μ α ≤ ζ_in μ α x ^ 2 ∧
      1 ≤ (F.bandHi μ - α - F.B 0 μ (uc μ + x)) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))) ∧
      (1 / 2 : ℝ) * Real.sqrt (ζ_in μ α x ^ 2 - 4 * μ₀_loc μ α) *
        derivWithin (ζ_in μ α) (Icc (-x_in) x_in) x =
        arccoshR ((F.bandHi μ - α - F.B 0 μ (uc μ + x)) /
          (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x)))) := by
    intro μ hμ α hα x hx ht2_ge
    have htR1 : t μ x ∈ Icc (-R1) R1 := ht_maps_R1 μ hμ x hx
    have htR : t μ x ∈ Icc (-R) R := ⟨by linarith [htR1.1, hR1_le], htR1.2.trans hR1_le⟩
    have hζ2_ge : 4 * μ₀_loc μ α ≤ ζ_in μ α x ^ 2 := by
      have hs := hζt_sign μ hμ α (hsubδ0 hα) (t μ x) htR1
      rcases eq_or_lt_of_le ht2_ge with heq | hlt
      · have h2 : ζ_in μ α x ^ 2 = 4 * μ₀_loc μ α := hs.2.mpr heq.symm
        linarith
      · have h1 : 0 ≤ (ζ_in μ α x ^ 2 - 4 * μ₀_loc μ α) * (t μ x ^ 2 - α) := hs.1
        nlinarith only [h1, hlt]
    have hmos := hζt_moser μ hμ α (hsubδ0 hα) (t μ x) htR1
    rw [abs_of_nonneg (sub_nonneg.mpr hζ2_ge), abs_of_nonneg (sub_nonneg.mpr ht2_ge)] at hmos
    have hα_in_δK : α ∈ Icc (-δ_K) δ_K :=
      hsubα0 ⟨by linarith [hα.1, hδ0_α1, hα1_le], hα.2.trans (hδ0_α1.trans hα1_le)⟩
    have hd_disp := (hdisp_t μ hμ α hα_in_δK (t μ x) htR).1 ht2_ge
    obtain ⟨hxot_eq, hxt'_eq⟩ := hxot_eq_all μ hμ x hx
    refine ⟨hζ2_ge, by simpa only [hxot_eq] using hd_disp.2, ?_⟩
    rw [hζin_d μ hμ α (hsubδ0 hα) x hx, ← mul_assoc, hmos, hd_disp.1, hxot_eq, mul_assoc, hxt'_eq, mul_one]
  have hζin_disp_le : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ∀ x ∈ Icc (-x_in) x_in, t μ x ^ 2 ≤ α →
      ζ_in μ α x ^ 2 ≤ 4 * μ₀_loc μ α ∧
      -1 < (F.bandHi μ - α - F.B 0 μ (uc μ + x)) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))) ∧
      (F.bandHi μ - α - F.B 0 μ (uc μ + x)) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))) ≤ 1 ∧
      (1 / 2 : ℝ) * Real.sqrt (4 * μ₀_loc μ α - ζ_in μ α x ^ 2) *
        derivWithin (ζ_in μ α) (Icc (-x_in) x_in) x =
        Real.arccos ((F.bandHi μ - α - F.B 0 μ (uc μ + x)) /
          (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x)))) := by
    intro μ hμ α hα x hx ht2_le
    have htR1 : t μ x ∈ Icc (-R1) R1 := ht_maps_R1 μ hμ x hx
    have htR : t μ x ∈ Icc (-R) R := ⟨by linarith [htR1.1, hR1_le], htR1.2.trans hR1_le⟩
    have hζ2_le : ζ_in μ α x ^ 2 ≤ 4 * μ₀_loc μ α := by
      have hs := hζt_sign μ hμ α (hsubδ0 hα) (t μ x) htR1
      rcases eq_or_lt_of_le ht2_le with heq | hlt
      · have h2 : ζ_in μ α x ^ 2 = 4 * μ₀_loc μ α := hs.2.mpr heq
        linarith
      · have h1 : 0 ≤ (ζ_in μ α x ^ 2 - 4 * μ₀_loc μ α) * (t μ x ^ 2 - α) := hs.1
        nlinarith only [h1, hlt]
    have hmos := hζt_moser μ hμ α (hsubδ0 hα) (t μ x) htR1
    rw [abs_of_nonpos (sub_nonpos.mpr hζ2_le), neg_sub, abs_of_nonpos (sub_nonpos.mpr ht2_le), neg_sub] at hmos
    have hα_in_δK : α ∈ Icc (-δ_K) δ_K :=
      hsubα0 ⟨by linarith [hα.1, hδ0_α1, hα1_le], hα.2.trans (hδ0_α1.trans hα1_le)⟩
    have hd_disp := (hdisp_t μ hμ α hα_in_δK (t μ x) htR).2 ht2_le
    obtain ⟨hxot_eq, hxt'_eq⟩ := hxot_eq_all μ hμ x hx
    refine ⟨hζ2_le, by simpa only [hxot_eq] using hd_disp.2.1, by simpa only [hxot_eq] using hd_disp.2.2, ?_⟩
    rw [hζin_d μ hμ α (hsubδ0 hα) x hx, ← mul_assoc, hmos, hd_disp.1, hxot_eq, mul_assoc, hxt'_eq, mul_one]
  have hζt_well_moser : ∀ μ ∈ K, ∀ α ∈ Icc 0 δ0, ∀ τ ∈ Icc (-Real.sqrt α) (Real.sqrt α),
      (1 / 2 : ℝ) * Real.sqrt (4 * μ₀_loc μ α - ζ_t μ α τ ^ 2) *
        derivWithin (ζ_t μ α) (Icc (-R1) R1) τ =
        Real.arccos ((F.bandHi μ - α - F.B 0 μ (uc μ + x_of_t μ τ)) /
          (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x_of_t μ τ)))) *
          derivWithin (x_of_t μ) (Icc (-R1) R1) τ := by
    intro μ hμ α hα τ hτ
    have hαI : α ∈ Icc (-δ0) δ0 := ⟨by linarith [hα.1], hα.2⟩
    have hαR1 : α < R1 ^ 2 := by linarith [h8α1, hδ0_α1, hα1_pos, hα.2]
    have hτ2 : τ ^ 2 ≤ α := by
      have : |τ| ≤ Real.sqrt α := abs_le.mpr hτ
      have h1 := pow_le_pow_left₀ (abs_nonneg τ) this 2
      rw [sq_abs, Real.sq_sqrt hα.1] at h1; exact h1
    have hsq_lt : Real.sqrt α < R1 := (Real.sqrt_lt' hR1_pos).mpr hαR1
    have hτR1 : τ ∈ Icc (-R1) R1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hτR : τ ∈ Icc (-R) R := ⟨by linarith [hτR1.1, hR1_le], hτR1.2.trans hR1_le⟩
    have hζ2 : ζ_t μ α τ ^ 2 ≤ 4 * μ₀_loc μ α := by
      have hs := hζt_sign μ hμ α (hsubδ0 hαI) τ hτR1
      rcases eq_or_lt_of_le hτ2 with heq | hlt
      · rw [hs.2.mpr heq]
      · nlinarith only [hs.1, hlt]
    have hmos := hζt_moser μ hμ α (hsubδ0 hαI) τ hτR1
    rw [abs_of_nonpos (sub_nonpos.mpr hζ2), neg_sub, abs_of_nonpos (sub_nonpos.mpr hτ2), neg_sub] at hmos
    have hα_in_δK : α ∈ Icc (-δ_K) δ_K :=
      hsubα0 ⟨by linarith [hαI.1, hδ0_α1, hα1_le], hαI.2.trans (hδ0_α1.trans hα1_le)⟩
    have hdisp := (hdisp_t μ hμ α hα_in_δK τ hτR).2 hτ2
    have hxt_eq : derivWithin (x_of_t μ) (Icc (-R1) R1) τ = derivWithin (x_of_t μ) (Icc (-R) R) τ := by
      rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_one]
      exact iteratedDerivWithin_Icc_subset (by linarith) (by linarith) (Icc_subset_Icc (by linarith) hR1_le)
        ((hx_J.1 μ hμ).of_le (by norm_num)) hτR1
    rw [hmos, hdisp.1, hxt_eq]
  exact ⟨{
    huc_cont, hhi_cont, r_u, R, R1, α1, δ0, x_in, z_lo, m_hi, e_lo, c_t, c_in, cZ, cmu0, Cmu0, γ_gap,
    t, x_of_t, ζ_t, μ₀_loc, ζ_in,
    hr_u_pos, hr_u_le, hR_pos, hR1_pos, hR1_le, hα1_pos, h8α1,
    hδ0_pos, hδ0_e, hδ0_α1, hδ0_gap, hδ0_ct, hδ0_z, hδ0_small, hδ0_4m,
    hx_in_pos, hx_in_ru, hx_in_η, hz_lo_pos, hm_hi_nn, he_lo_pos, hc_t_pos, hc_in_pos,
    hcZ_pos := hC_Z_pos, hcmu0_pos, hCmu0_ge, hγ_gap_pos,
    hE0_lb, ht_J, ht_zero, ht'_lb, ht_sq, hx_J, hx_zero, hx_inv, hx'_pos,
    hμ0_formula := fun μ hμ α hα => by
      rw [hμ0_eq μ α]
      have hα_δK : α ∈ Icc (-δ_K) δ_K := hsubα0 (Icc_subset_Icc (by linarith [hδ0_α1, hα1_le]) (hδ0_α1.trans hα1_le) hα)
      have hαR : α ≤ R ^ 2 / 4 := by
        have h1 : α ≤ α0 := hα.2.trans (hδ0_α1.trans hα1_le)
        linarith
      exact congrArg (fun x => -(α / 2) * x)
        (wtObs_congr_on hR_pos hαR fun τ hτ => congrArg Neg.neg (hKf_eq μ hμ α hα_δK τ hτ))
    hμ0_zero, hμ0_cd, hμ0_slope_lo,
    hμ0_slope_hi := fun μ hμ α hα => (abs_le.mp (hμ0_bd μ hμ α hα).2).2.trans (le_max_right _ _),
    hμ0_cont, hμ0_in_m, hζt_J, hζt_alpha, hζt_sign, hζt_turn,
    ht_maps_R1, hζin_eq := fun _ _ _ => rfl, hζin_J, hζin_slope_lo,
    hζin_pos_R, hζin_neg_L, hgap := fun μ hμ u hu h => by linarith [hgap μ hμ u hu h],
    hζin_disp_ge, hζin_disp_le, ht2_ge_overlap, hζt_well_moser
  }⟩

end FormalResearch.JacobiEigenvectors.Charts
