module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HoleStitch
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HoleInst
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HoleSize
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Height
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Lower
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Close
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Amp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperBound

/-!
# FIVE-U package E6, step S8 (θ-size lemma)

For widths `e_k` whose squares are *additively* close to the comparison weights in the window `[n-j, n+j]`,
`|e_k² - cmbW_k| ≤ η (log c/c) xj1(k)²` (this is what `high_close`, `coshm1_le_II`, `coshm1_ge_II` and `arcosh_sq_lip` give for the
true widths `ε'_k = η_k xj1(k)`), the relative corrections `θ_a = e_{⌊a⌋}²/cmbW_a - 1` of `hole_stitch` / `width_corr` satisfy
(`theta_size`): `e_k² = cmbW_k (1 + θ_k)` in the window, `1 + θ ≥ 0`, `|θ_n| ≤ K_n η log c/c`
(`η♯² ≥ w₀`, `etaSharp_sq_lower`) and `thetaCost ≤ K_θ η log c/c` (`xj1 ≤ 2 s1`, `s1` ratio bounds, `∑ 1/m² ≤ 2`).
Class: proved.
-/

@[expose] public section

open Set Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb UpperDesign UpperE1 OuterStrip FormalResearch.Special

/-- The relative width correction of a width sequence `e`: `θ_a = e_{⌊a⌋}² / cmbW_a - 1`. -/
noncomputable def thetaOf (P : UpperParams) (c : ℝ) (e : ℕ → ℝ) (a : ℝ) : ℝ :=
  e ⌊a⌋₊ ^ 2 / cmbW P c a - 1

/-- The relative width correction of a width sequence `e` over `D`. -/
noncomputable def thetaOfD (D : OuterTipDatum) (P : UpperParams) (c : ℝ) (e : ℕ → ℝ) (a : ℝ) : ℝ :=
  e ⌊a⌋₊ ^ 2 / cmbWOf D P c a - 1

lemma thetaOfD_virasoro (P : UpperParams) {c : ℝ} (hc : 0 < c) (e : ℕ → ℝ) (a : ℝ) :
    thetaOfD virasoroOuterTipDatum P c e a = thetaOf P c e a := by
  unfold thetaOfD thetaOf
  rw [cmbWOf_virasoro P hc]

lemma sum_Icc1_inv_sq_le2 (j : ℕ) : ∑ m ∈ Finset.Icc 1 j, 1 / ((m : ℝ) ^ 2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have key : ∀ j : ℕ, 1 ≤ j → ∑ m ∈ Finset.Icc 1 j, 1 / ((m : ℝ) ^ 2) ≤ 2 - 1 / (j : ℝ) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
        have : 1 / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / (((k + 1 : ℕ) : ℝ)) := by
          push_cast
          rw [div_sub_div _ _ hk0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hk0]
        linarith only [ih, this]
    have := key j hj
    have : 0 ≤ 1 / (j : ℝ) := by positivity
    linarith

/-- `ε_tip(x) ≤ Q λ` for `x ≥ ξ_* + ρ₀` (`y(x) ≥ y₀`, `β c^{2/3} = κ/λ`). -/
lemma epsTip_le_lam {ρ0 : ℝ} (hρ : 0 < ρ0) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ c : ℝ, 0 < c → ∀ x : ℝ, xiStar + ρ0 ≤ x → epsTip c x ≤ Q * lam c := by
  obtain ⟨y0, hy0, hy⟩ := UpperE8.yOfX_lower hρ
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hpi := Real.pi_pos
  have ha1 : 0 < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
  set Q : ℝ := |airyZero 1| * (π / (2 * √2)) / kappaComb * (y0 ^ 2)⁻¹ with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨Q, hQ0, fun c hc0 x hx => ?_⟩
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hxi : xiStar < x := by linarith
  obtain ⟨hyp, hy1⟩ := UpperE1.yOfX_mem hxi
  have hyx := hy x hx
  have hb := betaTip_mul_rpow hc0
  have hneg : (yOfX x) ^ (-2 : ℤ) = (yOfX x ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  have hyi : (yOfX x ^ 2)⁻¹ ≤ (y0 ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hy0.le hyx 2)
  have hbpos : 0 < betaTip * c ^ (2 / 3 : ℝ) := by rw [hb]; positivity
  unfold epsTip
  rw [hneg]
  have h2 : (yOfX x ^ 2)⁻¹ - yOfX x ^ 2 ≤ (y0 ^ 2)⁻¹ := by
    have : 0 ≤ yOfX x ^ 2 := by positivity
    linarith only [hyi, this]
  have h3 : |airyZero 1| / (betaTip * c ^ (2 / 3 : ℝ)) * (π / (2 * √2)) * ((yOfX x ^ 2)⁻¹ - yOfX x ^ 2) ≤
      |airyZero 1| / (betaTip * c ^ (2 / 3 : ℝ)) * (π / (2 * √2)) * (y0 ^ 2)⁻¹ := by
    gcongr
  refine h3.trans (le_of_eq ?_)
  rw [hb, hQ]; field_simp

lemma epsTip_le_one_far {ρ0 : ℝ} (hρ : 0 < ρ0) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar + ρ0 ≤ x → epsTip c x ≤ 1 := by
  obtain ⟨Q, hQ0, hQ⟩ := epsTip_le_lam hρ
  obtain ⟨cl, hcl1, hcl⟩ := lam_le_of_large (show 0 < 1 / Q by positivity)
  refine ⟨cl, hcl1, fun c hc x hx => ?_⟩
  have hc0 : 0 < c := by linarith
  refine (hQ c hc0 x hx).trans ?_
  calc Q * lam c ≤ Q * (1 / Q) := mul_le_mul_of_nonneg_left (hcl c hc) hQ0.le
    _ = 1 := by field_simp

/-- `η♯² ≥ w₀ > 0` for `a ≥ N_split` (`x ≥ x_split ≥ ξ_* + r`, `coshm1II ≥ y₁`, `arcosh²(1+X) ≥ 2X/(1+X)`). -/
theorem etaSharpOf_sq_lower (D : OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ w0 : ℝ, 0 < w0 ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, (Nsplit P.toCutoffParams c : ℝ) ≤ a → w0 ≤ etaSharpOf D P c a ^ 2 := by
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_geOf D P0 hν
  obtain ⟨y1, hy1, hy1c⟩ := UpperE8.coshm1II_lower hrx
  obtain ⟨ce, hce1, hce⟩ := epsTip_le_one_far hrx
  obtain ⟨c1m, hc1m, hm⟩ := UpperE8.chiTildeOf_mono D P0 hν
  have hν0 : 0 < P0.ν0 := P0.ν0_pos
  have hKd := P0.Kδ_pos
  refine ⟨y1 / ((1 + y1) * (2 * π ^ 2)), by positivity, fun P hP => ?_⟩
  subst hP
  refine ⟨max (max (max c1x c1m) (max ce ((16 * P.Kδ) ^ 2 + 1))) (max 2 (2 / P.ν0)),
    le_trans hc1x (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro c hc a ha
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcx, hcm⟩, hcee, hcd⟩, hc2, hcn⟩ := hc
  have hc1 : 1 < c := by linarith
  have hNge := nsplit_ge P.toCutoffParams hcn
  have hmono := (hm c hcm).1
  have hax : chiTildeOf D P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ) ≤ chiTildeOf D P.toCutoffParams c a :=
    hmono (mem_Ici.2 hNge.1) (mem_Ici.2 (le_trans hNge.1 ha)) ha
  have hxsp := hxs c hcx
  have hxs' : xiStar + rx ≤ chiTildeOf D P.toCutoffParams c a := le_trans hxsp hax
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ1 := (delta_lt_quarter P.toCutoffParams hcd).le
  have hX := hy1c P c _ hc1 hδ0 hδ1 hxs' (hce c hcee _ hxs')
  set X := coshm1II P c (chiTildeOf D P.toCutoffParams c a) with hXdef
  have hX0 : 0 < X := lt_of_lt_of_le hy1 hX
  have h1 := UpperE8.arcosh_sq_ge hX0
  have h2 : y1 / (1 + y1) ≤ X / (1 + X) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hX, hy1]
  have h3 : etaSharpOf D P c a ^ 2 = Real.arcosh (1 + X) ^ 2 / (4 * π ^ 2) := by
    show (Real.arcosh (1 + X) / (2 * π)) ^ 2 = _
    rw [div_pow]; ring
  rw [h3, le_div_iff₀ (by positivity)]
  have h4 : 2 * y1 / (1 + y1) ≤ 2 * X / (1 + X) := by
    rw [mul_div_assoc, mul_div_assoc]; linarith only [h2]
  have : y1 / ((1 + y1) * (2 * π ^ 2)) * (4 * π ^ 2) = 2 * y1 / (1 + y1) := by field_simp; ring
  rw [this]; linarith only [h4, h1]

theorem etaSharp_sq_lower (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ w0 : ℝ, 0 < w0 ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, (Nsplit P.toCutoffParams c : ℝ) ≤ a → w0 ≤ etaSharp P c a ^ 2 := by
  obtain ⟨w0, hw0, h⟩ := etaSharpOf_sq_lower virasoroOuterTipDatum P0 hν
  refine ⟨w0, hw0, fun P hP => ?_⟩
  obtain ⟨c1, hc1, hc⟩ := h P hP
  refine ⟨c1, hc1, fun c hcc a ha => ?_⟩
  have h1 := hc c hcc a ha
  rwa [etaSharpOf_virasoro P (show 0 < c by linarith)] at h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.etaSharp_sq_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etaSharp_sq_lower

/-- `cmbWOf D > 0` for `a ≥ ν₀ c/4`. -/
theorem cmbWOf_pos (D : OuterTipDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, P.ν0 * c / 4 ≤ a → 0 < cmbWOf D P c a := by
  obtain ⟨A, c1z, hA, hc1z, hsize⟩ := s1_size_lowOf D P.toCutoffParams hν
  obtain ⟨c1m, hc1m, hm⟩ := UpperE8.chiTildeOf_mono D P.toCutoffParams hν
  have hν0 : 0 < P.ν0 := P.toCutoffParams.ν0_pos
  have hKd := P.Kδ_pos
  refine ⟨max (max c1z c1m) (max ((16 * P.Kδ) ^ 2 + 1) (4 / P.ν0 + 2)), le_trans hc1z
    (le_trans (le_max_left _ _) (le_max_left _ _)), fun c hc a ha => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcz, hcm⟩, hcd, hc4⟩ := hc
  have hc1 : 1 < c := by
    have : 0 < 4 / P.ν0 := by positivity
    linarith
  have ha1 : 1 ≤ a := by
    have : 4 ≤ P.ν0 * c := by
      have := (div_le_iff₀ hν0).1 (by linarith : 4 / P.ν0 ≤ c); linarith
    linarith
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ1 := (delta_lt_quarter P.toCutoffParams hcd).le
  have hxi := (hm c hcm).2 a ha1
  have hX := (coshm1II_facts P hc1 hxi hδ0 hδ1).1
  have he : 0 < etaSharpOf D P c a := by
    unfold etaSharpOf
    exact div_pos (Real.arcosh_pos (by linarith)) (by positivity)
  obtain ⟨h0, -⟩ := hsize c hcz a ha
  unfold cmbWOf
  positivity

theorem cmbW_pos (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, P.ν0 * c / 4 ≤ a → 0 < cmbW P c a := by
  obtain ⟨c1, hc1, h⟩ := cmbWOf_pos virasoroOuterTipDatum P hν
  refine ⟨c1, hc1, fun c hc a ha => ?_⟩
  have h1 := h c hc a ha
  rwa [cmbWOf_virasoro P (show 0 < c by linarith)] at h1

set_option maxHeartbeats 1000000 in
theorem theta_sizeOf (D : OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ Kθ Kn : ℝ, 0 ≤ Kθ ∧ 0 ≤ Kn ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n → ∀ (η : ℝ) (e : ℕ → ℝ), 0 ≤ η →
      (∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
        |e k ^ 2 - cmbWOf D P c (k : ℝ)| ≤ η * (Real.log c / c) * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2) →
      (∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
        e k ^ 2 = cmbWOf D P c (k : ℝ) * (1 + thetaOfD D P c e (k : ℝ))) ∧
      (∀ m ∈ Finset.Icc 1 ⌊c / Real.log c⌋₊,
        0 ≤ 1 + thetaOfD D P c e ((n : ℝ) + m) ∧ 0 ≤ 1 + thetaOfD D P c e ((n : ℝ) - m)) ∧
      |thetaOfD D P c e (n : ℝ)| ≤ Kn * (η * (Real.log c / c)) ∧
      thetaCostOf D P c n ⌊c / Real.log c⌋₊ (thetaOfD D P c e) ≤ Kθ * (η * (Real.log c / c)) := by
  obtain ⟨C0, c1h, hC0, hc1h, hhyp⟩ := hole_hypsOf D P0 hν
  obtain ⟨A, c1z, hA, hc1z, hsize⟩ := s1_size_lowOf D P0 hν
  obtain ⟨w0, hw0, hweta'⟩ := etaSharpOf_sq_lower D P0 hν
  refine ⟨16 * Real.exp (2 * C0), 1 / w0, by positivity, by positivity, fun P hP => ?_⟩
  subst hP
  obtain ⟨c1e, hc1e, hweta⟩ := hweta' P rfl
  obtain ⟨c1p, hc1p, hpos⟩ := cmbWOf_pos D P hν
  have hν0 : 0 < P.ν0 := P.toCutoffParams.ν0_pos
  refine ⟨max (max (max c1h c1z) (max c1e c1p))
    (max (max (20 / P.ν0) (Real.exp (8 / P.ν0))) (max (4 * 68 ^ 2 + 2) 3)),
    le_trans hc1h (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)), ?_⟩
  intro c hc n hnN η e hη hH
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hch, hcz⟩, hce, hcp⟩, ⟨hc12, hcexp⟩, hc68, hc3⟩ := hc
  set P0 := P.toCutoffParams with hP0
  have hc0 : 0 < c := by linarith
  have hlogc : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog0 : 0 < Real.log c := by linarith
  set T : ℝ := Real.log c / c with hT
  have hT0 : 0 ≤ T := by positivity
  set j : ℕ := ⌊c / Real.log c⌋₊ with hj
  have h2c : 2 / P.ν0 ≤ c := le_trans (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 20) hν0.le) hc12
  have hNge := nsplit_ge P0 h2c
  have hnn : P.ν0 * c / 2 ≤ (n : ℝ) := le_trans hNge.2 hnN
  have hνc : 20 ≤ P.ν0 * c := by have := (div_le_iff₀ hν0).mp hc12; linarith
  have hjle : (j : ℝ) ≤ c / Real.log c := Nat.floor_le (by positivity)
  have hjn : (j : ℝ) ≤ P.ν0 * c / 8 := by
    have h8 : 8 / P.ν0 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr hcexp
    have : c / Real.log c ≤ P.ν0 * c / 8 := by
      rw [div_le_iff₀ hlog0]
      have : 8 ≤ Real.log c * P.ν0 := by rwa [div_le_iff₀ hν0] at h8
      nlinarith only [this, hc0]
    linarith
  have hjn' : j ≤ n := by
    have : (j : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hn2 : (2 : ℝ) ≤ n := by linarith
  -- sizes of window indices
  have hwin : ∀ k : ℕ, n - j ≤ k → k ≤ n + j → P.ν0 * c / 4 ≤ (k : ℝ) ∧ |(k : ℝ) - n| ≤ n / 2 := by
    intro k hk1 hk2
    have h1 : (n : ℝ) - j ≤ k := by
      have : ((n - j : ℕ) : ℝ) ≤ k := by exact_mod_cast hk1
      rwa [Nat.cast_sub hjn'] at this
    have h2 : (k : ℝ) ≤ n + j := by exact_mod_cast hk2
    refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨hscale, -⟩ := hhyp P rfl c hch
  have hs1pos : 0 < deriv (chiTildeOf D P0 c) (n : ℝ) := hscale.pos n (by linarith)
  -- pointwise: `cmbWOf D k |θ k| ≤ 4 e^{2C0} η T s1(n)²`
  have hθk : ∀ k : ℕ, n - j ≤ k → k ≤ n + j →
      cmbWOf D P c (k : ℝ) * |thetaOfD D P c e (k : ℝ)| ≤ 4 * Real.exp (2 * C0) * (η * T) * deriv (chiTildeOf D P0 c) (n : ℝ) ^ 2 := by
    intro k hk1 hk2
    obtain ⟨hk4, hkn⟩ := hwin k hk1 hk2
    have hW := hpos c hcp (k : ℝ) hk4
    have hθ : cmbWOf D P c (k : ℝ) * |thetaOfD D P c e (k : ℝ)| = |e k ^ 2 - cmbWOf D P c (k : ℝ)| := by
      unfold thetaOfD
      rw [Nat.floor_natCast, ← abs_of_pos hW, ← abs_mul, abs_of_pos hW]
      congr 1
      field_simp
    rw [hθ]
    refine (hH k hk1 hk2).trans ?_
    obtain ⟨h0, h1, -, -, -⟩ := hsize c hcz (k : ℝ) hk4
    have hr := (hscale.s1_ratio hn2 hkn).2
    have hx : xj1Of D.toOuterStripDatum P0 c (k : ℝ) ≤ 2 * (Real.exp C0 * deriv (chiTildeOf D P0 c) (n : ℝ)) := by linarith
    have hx2 : xj1Of D.toOuterStripDatum P0 c (k : ℝ) ^ 2 ≤ 4 * Real.exp (2 * C0) * deriv (chiTildeOf D P0 c) (n : ℝ) ^ 2 := by
      have e1 : Real.exp (2 * C0) = Real.exp C0 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      calc xj1Of D.toOuterStripDatum P0 c (k : ℝ) ^ 2 ≤ (2 * (Real.exp C0 * deriv (chiTildeOf D P0 c) (n : ℝ))) ^ 2 :=
            pow_le_pow_left₀ h0.le hx 2
        _ = 4 * Real.exp (2 * C0) * deriv (chiTildeOf D P0 c) (n : ℝ) ^ 2 := by rw [e1]; ring
    have hηT : 0 ≤ η * T := mul_nonneg hη hT0
    calc η * T * xj1Of D.toOuterStripDatum P0 c (k : ℝ) ^ 2 ≤ η * T * (4 * Real.exp (2 * C0) * deriv (chiTildeOf D P0 c) (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hx2 hηT
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    obtain ⟨hk4, -⟩ := hwin k hk1 hk2
    have hW := hpos c hcp (k : ℝ) hk4
    unfold thetaOfD
    rw [Nat.floor_natCast]
    field_simp
    ring
  · intro m hm
    have hcm : ∀ a : ℝ, 0 ≤ 1 + thetaOfD D P c e a := fun a => by
      unfold thetaOfD
      have : 0 ≤ e ⌊a⌋₊ ^ 2 / cmbWOf D P c a := div_nonneg (sq_nonneg _) (by unfold cmbWOf; positivity)
      linarith
    exact ⟨hcm _, hcm _⟩
  · have hW := hpos c hcp (n : ℝ) (by linarith)
    have hxn : 0 < xj1Of D.toOuterStripDatum P0 c (n : ℝ) := (hsize c hcz (n : ℝ) (by linarith)).1
    have hn' := hH n (Nat.sub_le n j) (Nat.le_add_right n j)
    have he2 := hweta c hce (n : ℝ) hnN
    have hWn : cmbWOf D P c (n : ℝ) = etaSharpOf D P c (n : ℝ) ^ 2 * xj1Of D.toOuterStripDatum P0 c (n : ℝ) ^ 2 := by
      unfold cmbWOf; ring
    have hθ : |thetaOfD D P c e (n : ℝ)| = |e n ^ 2 - cmbWOf D P c (n : ℝ)| / cmbWOf D P c (n : ℝ) := by
      unfold thetaOfD
      rw [Nat.floor_natCast, ← abs_of_pos hW, ← abs_div, abs_of_pos hW]
      congr 1
      field_simp
    rw [hθ, div_le_iff₀ hW]
    calc |e n ^ 2 - cmbWOf D P c (n : ℝ)| ≤ η * T * xj1Of D.toOuterStripDatum P0 c (n : ℝ) ^ 2 := hn'
      _ ≤ 1 / w0 * (η * T) * (etaSharpOf D P c (n : ℝ) ^ 2 * xj1Of D.toOuterStripDatum P0 c (n : ℝ) ^ 2) := by
          have h1 : 1 ≤ 1 / w0 * etaSharpOf D P c (n : ℝ) ^ 2 := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hw0]; linarith
          have hηT : 0 ≤ η * T := mul_nonneg hη hT0
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hηT (sq_nonneg (xj1Of D.toOuterStripDatum P0 c (n : ℝ))))
          nlinarith only [h2]
      _ = _ := by rw [hWn]
  · unfold thetaCostOf
    set s1n := deriv (chiTildeOf D P0 c) (n : ℝ) with hs1n
    have hterm : ∀ m ∈ Finset.Icc 1 j,
        (cmbWOf D P c ((n : ℝ) + m) * |thetaOfD D P c e ((n : ℝ) + m)| +
          cmbWOf D P c ((n : ℝ) - m) * |thetaOfD D P c e ((n : ℝ) - m)|) / (s1n ^ 2 * (m : ℝ) ^ 2) ≤
        8 * Real.exp (2 * C0) * (η * T) * (1 / (m : ℝ) ^ 2) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1
      have h1 := hθk (n + m) (by omega) (by omega)
      have h2 := hθk (n - m) (by omega) (by omega)
      have e1 : (((n + m : ℕ)) : ℝ) = (n : ℝ) + m := by push_cast; ring
      have e2 : (((n - m : ℕ)) : ℝ) = (n : ℝ) - m := by rw [Nat.cast_sub (by omega)]
      rw [e1] at h1
      rw [e2] at h2
      rw [div_le_iff₀ (by positivity)]
      have : 8 * Real.exp (2 * C0) * (η * T) * (1 / (m : ℝ) ^ 2) * (s1n ^ 2 * (m : ℝ) ^ 2) =
          8 * Real.exp (2 * C0) * (η * T) * s1n ^ 2 := by field_simp
      rw [this]; linarith only [h1, h2]
    calc _ ≤ ∑ m ∈ Finset.Icc 1 j, 8 * Real.exp (2 * C0) * (η * T) * (1 / (m : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = 8 * Real.exp (2 * C0) * (η * T) * ∑ m ∈ Finset.Icc 1 j, 1 / (m : ℝ) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 8 * Real.exp (2 * C0) * (η * T) * 2 :=
          mul_le_mul_of_nonneg_left (sum_Icc1_inv_sq_le2 j) (by positivity)
      _ = _ := by ring

theorem theta_size (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ Kθ Kn : ℝ, 0 ≤ Kθ ∧ 0 ≤ Kn ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n → ∀ (η : ℝ) (e : ℕ → ℝ), 0 ≤ η →
      (∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
        |e k ^ 2 - cmbW P c (k : ℝ)| ≤ η * (Real.log c / c) * xj1 P.toCutoffParams c (k : ℝ) ^ 2) →
      (∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
        e k ^ 2 = cmbW P c (k : ℝ) * (1 + thetaOf P c e (k : ℝ))) ∧
      (∀ m ∈ Finset.Icc 1 ⌊c / Real.log c⌋₊,
        0 ≤ 1 + thetaOf P c e ((n : ℝ) + m) ∧ 0 ≤ 1 + thetaOf P c e ((n : ℝ) - m)) ∧
      |thetaOf P c e (n : ℝ)| ≤ Kn * (η * (Real.log c / c)) ∧
      thetaCost P c n ⌊c / Real.log c⌋₊ (thetaOf P c e) ≤ Kθ * (η * (Real.log c / c)) := by
  obtain ⟨Kθ, Kn, hKθ, hKn, h⟩ := theta_sizeOf virasoroOuterTipDatum P0 hν
  refine ⟨Kθ, Kn, hKθ, hKn, fun P hP => ?_⟩
  obtain ⟨c1, hc1, hc⟩ := h P hP
  refine ⟨c1, hc1, fun c hcc n hnN η e hη hH => ?_⟩
  have hc0 : 0 < c := by linarith
  have hH' : ∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
      |e k ^ 2 - cmbWOf virasoroOuterTipDatum P c (k : ℝ)| ≤ η * (Real.log c / c) * xj1Of virasoroOuterTipDatum.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 := by
    intro k h1 h2; rw [cmbWOf_virasoro P hc0]; exact hH k h1 h2
  have h1 := hc c hcc n hnN η e hη hH'
  have hθfun : thetaOfD virasoroOuterTipDatum P c e = thetaOf P c e := funext fun a => thetaOfD_virasoro P hc0 e a
  simp only [cmbWOf_virasoro P hc0, hθfun, thetaCostOf_virasoro P hc0] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.theta_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theta_size

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
