
lemma fctPsi_imag_small_boundK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4) (h : (FctWarpSolveStmtK kind) K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ ∀ ε c ξ : ℝ, kindEps kind ε → c₀ ≤ c → 0 < ξ →
      ∀ τ : ℝ, τ ≠ 0 → |τ| ≤ c ^ (-(1 / 3 : ℝ)) →
        ‖mellinK0 c ((τ : ℂ) * Complex.I) ξ *
          ((c : ℂ) * (fctPsiK kind) K4 ε c ((fctWarpL1K kind) h ε c) ((fctWarpAlphaK kind) h ε c) ((τ : ℂ) * Complex.I))‖ ≤
          C * c * |τ| ^ (1 / 2 : ℝ) := by
  obtain ⟨MD, c0D, hMD0, hc0D, hDHG⟩ := (dcomp_ctHG_EJK kind) hK4 h
  obtain ⟨Cz, cz, hz⟩ := fctWarpZeroK_of_solve kind h
  obtain ⟨B, c0Dv, hvdata⟩ := (fctDcomp_vdataK kind) hK4 ⟨Cz, cz, fun ε c hε hc => (hz ε c hε hc).2⟩
  obtain ⟨CL1, c0L1, hCL10, hc0L1, hL1_bd⟩ := (zeroPairBoundsK kind h).L1_le
  obtain ⟨Cpk, hCpk0, hCpk⟩ := FctPhiKill.norm_phiPQ_le 8 8
  set c₀ : ℝ := max (max c0D (max c0L1 c0Dv)) 8
  set M_A : ℝ := (1 + |CL1| * Cpk) * (2 ^ 10 * MD)
  set C : ℝ := 2 * M_A
  refine ⟨C, c₀, by positivity, by linarith [le_max_right (max c0D (max c0L1 c0Dv)) (8 : ℝ)], fun ε c ξ hε hc hξ τ hτ hτc => ?_⟩
  have hc8 : 8 ≤ c := (le_max_right _ _).trans hc
  have hcpos : 0 < c := by linarith
  have hL1c := hL1_bd ε c hε (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hc)
  have hEJ := hDHG ε c hε (((le_max_left _ _).trans (le_max_left _ _)).trans hc)
  set L1 := (fctWarpL1K kind) h ε c
  set α := (fctWarpAlphaK kind) h ε c
  have hK_eq : mellinK0 c ((τ : ℂ) * Complex.I) ξ * ((c : ℂ) * (fctPsiK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I)) =
      (c : ℂ) * Complex.exp ((c : ℂ) * ((τ : ℂ) * Complex.I) * ((Real.log (π ^ 2 * ξ) - L1 : ℝ) : ℂ)) *
        (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L1) * (fctPsiK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I)) := by
    have hphi_dif : (c : ℂ) * mellinPhi ((τ : ℂ) * Complex.I) ξ =
        (c : ℂ) * mellinPhi ((τ : ℂ) * Complex.I) (fctXi1 L1) +
        (c : ℂ) * ((τ : ℂ) * Complex.I) * ((Real.log (π ^ 2 * ξ) - L1 : ℝ) : ℂ) := by
      unfold mellinPhi
      have hxi1 : 0 < fctXi1 L1 := fctXi1_pos L1
      have hlog : Complex.log ((π : ℂ) ^ 2 * (fctXi1 L1 : ℂ)) = (L1 : ℂ) := by
        have hp : Real.log (π ^ 2 * fctXi1 L1) = L1 := by
          unfold fctXi1
          rw [mul_div_cancel₀ _ (by positivity : π ^ 2 ≠ 0), Real.log_exp]
        rw [show (π : ℂ) ^ 2 * (fctXi1 L1 : ℂ) = ((π ^ 2 * fctXi1 L1 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_log (by positivity), hp]
      have hlogξ : Complex.log ((π : ℂ) ^ 2 * (ξ : ℂ)) = (Real.log (π ^ 2 * ξ) : ℂ) := by
        rw [show (π : ℂ) ^ 2 * (ξ : ℂ) = ((π ^ 2 * ξ : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_log (by positivity)]
      rw [hlog, hlogξ]; push_cast; ring
    have hm_rel : mellinK0 c ((τ : ℂ) * Complex.I) ξ =
        Complex.exp ((c : ℂ) * ((τ : ℂ) * Complex.I) * ((Real.log (π ^ 2 * ξ) - L1 : ℝ) : ℂ)) *
          mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L1) := by
      unfold mellinK0
      rw [hphi_dif, Complex.exp_add]
      ring
    rw [hm_rel]; ring
  have hexp_norm : ‖Complex.exp ((c : ℂ) * ((τ : ℂ) * Complex.I) * ((Real.log (π ^ 2 * ξ) - L1 : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : ((c : ℂ) * ((τ : ℂ) * Complex.I) * ((Real.log (π ^ 2 * ξ) - L1 : ℝ) : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  have hpsi_eq : mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L1) * (fctPsiK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I) =
      ((τ : ℂ) * Complex.I) * ∫ s in (0 : ℝ)..1, (fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I)) := by
    unfold fctPsiK fctWarpKAK
    have hne := mellinK0_ne_zero c (by simp : ((τ : ℂ) * Complex.I).re < 1) (fctXi1 L1)
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have ha_pos : 0 < c ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hcpos _
  have hKA_bd : ∀ s ∈ uIoc (0 : ℝ) 1,
      ‖(fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I))‖ ≤ M_A * (|τ| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := by
    intro s hs
    have hs_mem : s ∈ Ioc (0 : ℝ) 1 := by simpa [uIoc_of_le zero_le_one] using hs
    have hs0 : 0 < s := hs_mem.1
    have hs1 : s ≤ 1 := hs_mem.2
    set t : ℝ := s * τ
    have ht_ne : t ≠ 0 := mul_ne_zero hs0.ne' hτ
    have ht_eq : (s : ℂ) * ((τ : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by push_cast [t]; ring
    rw [ht_eq]
    have ht_abs : |t| ≤ c ^ (-(1 / 3 : ℝ)) := by
      rw [abs_mul, abs_of_pos hs0]
      calc s * |τ| ≤ 1 * |τ| := by gcongr
        _ = |τ| := one_mul _
        _ ≤ _ := hτc
    have ht_le1 : |t| ≤ 1 := ht_abs.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
    unfold fctWarpKAK fctWarpAK
    have hm_le : ‖mellinK0 c ((t : ℂ) * Complex.I) (fctXi1 L1)‖ ≤ 1 :=
      (norm_mellinK0_imag_le hcpos (fctXi1_pos L1) t).2.trans
        (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg t]) (by norm_num))
    have hg_bd : ‖stripG ((t : ℂ) * Complex.I)‖ ≤ t ^ 2 := by
      rw [stripG_imag_eq_neg_m ht_ne, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hankelEdgeM_nonneg (abs_nonneg t))]
      have hsq := hankelEdgeM_le_sq (abs_nonneg t)
      have hπ : Real.pi ^ 2 / 12 ≤ 1 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      calc hankelEdgeM |t| ≤ Real.pi ^ 2 / 12 * |t| ^ 2 := hsq
        _ ≤ 1 * |t| ^ 2 := by gcongr
        _ = t ^ 2 := by simp [sq_abs]
    have hpk_bd : ‖(L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((t : ℂ) * Complex.I)‖ ≤ |CL1| * Cpk * t ^ 2 := by
      have hp := hCpk ha_pos (by simp : 0 ≤ ((t : ℂ) * Complex.I).re)
      rw [show ‖(t : ℂ) * Complex.I‖ = |t| by simp] at hp
      have hm1 : min ((|t| / c ^ (-(1 / 12 : ℝ))) ^ 8) 1 ≤ (|t| / c ^ (-(1 / 12 : ℝ))) ^ 8 := min_le_left _ _
      have hdiv : c ^ (-(2 / 3 : ℝ)) * (|t| / c ^ (-(1 / 12 : ℝ))) ^ 8 = |t| ^ 8 := by
        rw [div_pow, ← Real.rpow_natCast (c ^ (-(1 / 12 : ℝ))) 8, ← Real.rpow_mul hcpos.le]
        have hpow_eq : (-(1 / 12 : ℝ)) * (8 : ℕ) = -(2 / 3 : ℝ) := by norm_num
        rw [hpow_eq]
        field_simp [(Real.rpow_pos_of_pos hcpos (-(2 / 3 : ℝ))).ne']
      have h82 : |t| ^ 8 ≤ t ^ 2 := by
        rw [← sq_abs t]
        have : |t| ^ 8 = |t| ^ 2 * |t| ^ 6 := by ring
        rw [this]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) ht_le1)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hL1c' : |L1| ≤ |CL1| * c ^ (-(2 / 3 : ℝ)) :=
        hL1c.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      calc |L1| * ‖FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((t : ℂ) * Complex.I)‖
          ≤ (|CL1| * c ^ (-(2 / 3 : ℝ))) * (Cpk * (|t| / c ^ (-(1 / 12 : ℝ))) ^ 8) :=
            mul_le_mul hL1c' (hp.trans (mul_le_mul_of_nonneg_left hm1 hCpk0)) (norm_nonneg _) (by positivity)
        _ = |CL1| * Cpk * (c ^ (-(2 / 3 : ℝ)) * (|t| / c ^ (-(1 / 12 : ℝ))) ^ 8) := by ring
        _ = |CL1| * Cpk * |t| ^ 8 := by rw [hdiv]
        _ ≤ |CL1| * Cpk * t ^ 2 := mul_le_mul_of_nonneg_left h82 (by positivity)
    have hdhg_bd : ‖(fctDcompAtK kind) K4 c α ((t : ℂ) * Complex.I) * (ctHGk kind) ε ((t : ℂ) * Complex.I)‖ ≤
        2 ^ 10 * MD * |t| ^ (-(5 / 2 : ℝ)) := by
      have hb := hEJ.b0 t ht_ne
      unfold ejW at hb
      have hexp1 : Real.exp (-(π * 1 * |t|)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg Real.pi_pos.le zero_le_one) (abs_nonneg t)))
      have hp1 : (1 + |t|) ^ (10 + 0) ≤ 2 ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
      have hsub : (-(5 / 2 : ℝ)) - ((0 : ℕ) : ℝ) = -(5 / 2 : ℝ) := by norm_num
      rw [hsub] at hb
      have hrp_nn : 0 ≤ |t| ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg t) _
      calc _ ≤ MD * (|t| ^ (-(5 / 2 : ℝ)) * (1 + |t|) ^ (10 + 0) * Real.exp (-(π * 1 * |t|))) := hb
        _ ≤ MD * (|t| ^ (-(5 / 2 : ℝ)) * 2 ^ 10 * 1) := by gcongr
        _ = 2 ^ 10 * MD * |t| ^ (-(5 / 2 : ℝ)) := by ring
    have hpow_simp : t ^ 2 * |t| ^ (-(5 / 2 : ℝ)) = |t| ^ (-(1 / 2 : ℝ)) := by
      rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_add (abs_pos.mpr ht_ne)]
      congr 1; norm_num
    have hsplit_t : |t| ^ (-(1 / 2 : ℝ)) = |τ| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
      rw [show |t| = s * |τ| by rw [abs_mul, abs_of_pos hs0],
        Real.mul_rpow hs0.le (abs_nonneg τ), mul_comm]
    rw [mul_assoc, norm_mul, norm_mul]
    calc ‖mellinK0 c ((t : ℂ) * Complex.I) (fctXi1 L1)‖ *
          (‖stripG ((t : ℂ) * Complex.I) + (L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((t : ℂ) * Complex.I)‖ *
          ‖(fctDcompAtK kind) K4 c α ((t : ℂ) * Complex.I) * (ctHGk kind) ε ((t : ℂ) * Complex.I)‖)
        ≤ 1 * (((1 + |CL1| * Cpk) * t ^ 2) * (2 ^ 10 * MD * |t| ^ (-(5 / 2 : ℝ)))) := by
          refine mul_le_mul hm_le (mul_le_mul ((norm_add_le _ _).trans (by linarith)) hdhg_bd
            (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
      _ = M_A * (t ^ 2 * |t| ^ (-(5 / 2 : ℝ))) := by simp only [M_A]; ring
      _ = M_A * (|τ| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := by rw [hpow_simp, hsplit_t]
  have hint_s : IntervalIntegrable (fun s : ℝ => M_A * (|τ| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))) volume 0 1 :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))).const_mul
      (M_A * |τ| ^ (-(1 / 2 : ℝ)))).congr_ae (Filter.Eventually.of_forall fun s => by ring)
  have hint_KA : IntervalIntegrable (fun s : ℝ => (fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I))) volume 0 1 := by
    have hcont : ContinuousOn (fun s : ℝ => (fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I))) (Ioc 0 1) := by
      have hsub : ContinuousOn ((fctWarpKAK kind) K4 ε c L1 α) {z : ℂ | 0 ≤ z.re ∧ z.re < 1 ∧ z ≠ 0} :=
        fctWarpKA_continuousOn hcpos (by
          obtain ⟨v, hv, hs, -, -, hD_eq⟩ := hvdata ε c hε (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hc)
          exact (stripCompD_cont hv hs).congr fun z _ => by
            change (fctDcompK kind) K4 ((fctWarpAlphaK kind) h) ε c z = _
            exact hD_eq z)
      refine hsub.comp ((Complex.ofRealCLM.continuous.mul continuous_const).continuousOn) fun s hs => ?_
      have hs0 : 0 < s := hs.1
      refine ⟨by simp, by simp, ?_⟩
      simp [hs0.ne', hτ]
    have hcont' : ContinuousOn (fun s : ℝ => (fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I))) (uIoc 0 1) := by
      simpa [uIoc_of_le zero_le_one] using hcont
    exact IntervalIntegrable.mono_fun hint_s (hcont'.aestronglyMeasurable measurableSet_uIoc)
      (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => by
        have hs_mem : s ∈ Ioc (0 : ℝ) 1 := by simpa [uIoc_of_le zero_le_one] using hs
        have hs0 : 0 ≤ s := hs_mem.1.le
        calc ‖(fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I))‖
            ≤ M_A * (|τ| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := hKA_bd s hs
          _ ≤ ‖M_A * (|τ| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))‖ := le_abs_self _)
  have hint_norm : ‖∫ s in (0 : ℝ)..1, (fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I))‖ ≤
      C * |τ| ^ (-(1 / 2 : ℝ)) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (ae_of_all _ fun s hs => hKA_bd s (by rwa [uIoc_of_le zero_le_one])) hint_s
    have hval : ∫ s in (0 : ℝ)..1, s ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))]
      norm_num
    have hcomp : ∫ s in (0 : ℝ)..1, M_A * (|τ| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) =
        (2 * M_A) * |τ| ^ (-(1 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hval]; ring
    exact hbd.trans_eq hcomp
  rw [hK_eq, norm_mul, norm_mul, hexp_norm, mul_one, hpsi_eq, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos, show ‖(τ : ℂ) * Complex.I‖ = |τ| by simp]
  calc c * (|τ| * ‖∫ s in (0 : ℝ)..1, (fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I))‖)
      ≤ c * (|τ| * (C * |τ| ^ (-(1 / 2 : ℝ)))) := by gcongr
    _ = C * c * (|τ| * |τ| ^ (-(1 / 2 : ℝ))) := by ring
    _ = C * c * |τ| ^ (1 / 2 : ℝ) := by
        congr 1
        rw [show |τ| * |τ| ^ (-(1 / 2 : ℝ)) = |τ| ^ (1 : ℝ) * |τ| ^ (-(1 / 2 : ℝ)) by simp,
          ← Real.rpow_add (abs_pos.mpr hτ)]
        congr 1; norm_num

lemma fctPsi_imag_large_boundK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4) (h : (FctWarpSolveStmtK kind) K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ ∀ ε c ξ : ℝ, kindEps kind ε → c₀ ≤ c → 0 < ξ →
      ∀ τ : ℝ, τ ≠ 0 →
        ‖mellinK0 c ((τ : ℂ) * Complex.I) ξ *
          ((c : ℂ) * (fctPsiK kind) K4 ε c ((fctWarpL1K kind) h ε c) ((fctWarpAlphaK kind) h ε c) ((τ : ℂ) * Complex.I))‖ ≤
          C * |τ| ^ (-(5 / 2 : ℝ)) * (1 + |τ|) ^ 10 * Real.exp (-(π * |τ|)) := by
  obtain ⟨MD, c0D, hMD0, hc0D, hDHG⟩ := (dcomp_ctHG_EJK kind) hK4 h
  obtain ⟨c0P, MP, _, hPhiC⟩ := fctPhiC_left_edge_boundK kind hK4 h
  refine ⟨max MP 0 * MD, max c0D (max c0P 1), by positivity, le_max_of_le_right (le_max_right _ _),
    fun ε c ξ hε hc hξ τ hτ => ?_⟩
  set L1 := (fctWarpL1K kind) h ε c
  set α := (fctWarpAlphaK kind) h ε c
  have hEJ := hDHG ε c hε ((le_max_left _ _).trans hc)
  have hPC : ‖(fctPhiCK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I)‖ ≤ max MP 0 :=
    (hPhiC ε c hε (((le_max_left c0P 1).trans (le_max_right c0D _)).trans hc) τ).trans (le_max_left MP 0)
  have hc1 : 1 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hcpos : 0 < c := by linarith
  have hden_ne : (fctDcompAtK kind) K4 c α ((τ : ℂ) * Complex.I) * (ctHGk kind) ε ((τ : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero ((fctDcompAt_ne_zeroK kind) _) (ctHGk_ne_zero_of_closed_band kind ε (by simp) (by simp) (by simp [hτ]))
  have hpsi_eq : (c : ℂ) * (fctPsiK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I) =
      (fctPhiCK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I) *
        ((fctDcompAtK kind) K4 c α ((τ : ℂ) * Complex.I) * (ctHGk kind) ε ((τ : ℂ) * Complex.I)) := by
    unfold fctPhiCK
    rw [div_mul_cancel₀ _ hden_ne]
  have hm_le : ‖mellinK0 c ((τ : ℂ) * Complex.I) ξ‖ ≤ 1 :=
    (norm_mellinK0_imag_le hcpos hξ τ).2.trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg τ]) (by norm_num))
  have hb0 := hEJ.b0 τ hτ
  unfold ejW at hb0
  rw [hpsi_eq, norm_mul, norm_mul]
  calc ‖mellinK0 c ((τ : ℂ) * Complex.I) ξ‖ *
        (‖(fctPhiCK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I)‖ *
        ‖(fctDcompAtK kind) K4 c α ((τ : ℂ) * Complex.I) * (ctHGk kind) ε ((τ : ℂ) * Complex.I)‖)
      ≤ 1 * (max MP 0 * (MD * (|τ| ^ (-(5 / 2 : ℝ) - ((0 : ℕ) : ℝ)) * (1 + |τ|) ^ (10 + 0) * Real.exp (-(π * 1 * |τ|))))) :=
        mul_le_mul hm_le (mul_le_mul hPC hb0 (norm_nonneg _) (le_max_right _ _)) (by positivity) zero_le_one
    _ = max MP 0 * MD * |τ| ^ (-(5 / 2 : ℝ)) * (1 + |τ|) ^ 10 * Real.exp (-(π * |τ|)) := by
        simp only [Nat.cast_zero, sub_zero, add_zero, mul_one]; ring

lemma fctPsi_imag_small_bound {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ ∀ ε c ξ : ℝ, (ε = 1 ∨ ε = -1) → c₀ ≤ c → 0 < ξ →
      ∀ τ : ℝ, τ ≠ 0 → |τ| ≤ c ^ (-(1 / 3 : ℝ)) →
        ‖mellinK0 c ((τ : ℂ) * Complex.I) ξ *
          ((c : ℂ) * fctPsi K4 ε c (fctWarpL1 h ε c) (fctWarpAlpha h ε c) ((τ : ℂ) * Complex.I))‖ ≤
          C * |τ| ^ (-(5 / 2 : ℝ)) * (1 + |τ|) ^ 10 * Real.exp (-(π * |τ|)) := 
  fctPsi_imag_small_boundK StripKernelChoice.star hK4 ((FctWarpSolveStmtK_star K4).mpr h)

lemma fctPsi_imag_large_bound {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ ∀ ε c ξ : ℝ, (ε = 1 ∨ ε = -1) → c₀ ≤ c → 0 < ξ →
      ∀ τ : ℝ, τ ≠ 0 →
        ‖mellinK0 c ((τ : ℂ) * Complex.I) ξ *
          ((c : ℂ) * fctPsi K4 ε c (fctWarpL1 h ε c) (fctWarpAlpha h ε c) ((τ : ℂ) * Complex.I))‖ ≤
          C * |τ| ^ (-(5 / 2 : ℝ)) * (1 + |τ|) ^ 10 * Real.exp (-(π * |τ|)) :=
  fctPsi_imag_large_boundK StripKernelChoice.star hK4 ((FctWarpSolveStmtK_star K4).mpr h)
