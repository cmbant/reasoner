import re
HEAD = open('/home/user/scratch/lane-as1/.work/gen/FctLeftEdgeBound.HEAD.lean').read().split('\n')
# 1-based line numbers from the HEAD file
L = lambda a, b: HEAD[a-1:b]
# locate boundaries by content
i_thm = next(i for i,x in enumerate(HEAD) if x.startswith('theorem fctPhiC_left_edge_bound'))  # 0-based
i_set = next(i for i,x in enumerate(HEAD) if x.startswith('set_option maxHeartbeats 800000 in') and i>i_thm-3)
i_set = i_thm-1
i_hD_conj = next(i for i,x in enumerate(HEAD) if x.startswith('  have hD_conj'))
i_setK0 = next(i for i,x in enumerate(HEAD) if x.startswith('  set K0 : ℝ'))
i_hHGc2 = next(i for i,x in enumerate(HEAD) if x.startswith('  have hHG_c2 :') and i > i_hD_conj)
i_core = next(i for i,x in enumerate(HEAD) if x.startswith('  -- Core positive'))
i_end = next(i for i,x in enumerate(HEAD) if x.startswith('/-- info: \'FormalResearch.SignUncertainty.fctPhiC_left_edge_bound\''))
assert i_hHGc2 < i_core

header = '''set_option maxHeartbeats 800000 in
/-- **Uniform left-edge bound** (`fct:splitting` (2), the left-boundary bullet of Lemma FCT.6(2)) for the kernel `kind`:
uniformly for `c ≥ c₀`, every sign `ε` admitted by `kindEps kind`, and `τ ∈ ℝ`, `‖Φ_c(iτ)‖ ≤ M` for the kernel-`kind`
splitting function `fctPhiCK`. The `.star` case is `fctPhiC_left_edge_bound`; the `.ce` case uses the imaginary-axis
facts of `H_CE = H_* ρ` (`ctHGk_imag_far_deriv_leK`, `ctHGk_imag_near_boundsK`) and the band of `KernelBandFacts`.
Class: proved; the constants are uniform in `(ε, c, τ)`. -/
theorem fctPhiC_left_edge_boundK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK kind K4) :
    ∃ c₀ M : ℝ, 0 ≤ M ∧ ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c →
      ∀ τ : ℝ, ‖fctPhiCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c)
        ((τ : ℂ) * Complex.I)‖ ≤ M := by
  set c0_pair : ℝ := h.choose_spec.choose
  obtain ⟨Cz, c0z, hz⟩ := fctWarpZeroK_of_solve kind h
  obtain ⟨CL1, c0L1, hCL10, hc0L1, hL1_bd⟩ := abs_fctWarpL1_leK kind h
  obtain ⟨B_D, c0D, hD_vdata⟩ := fctDcomp_vdataK kind hK4 ⟨Cz, c0z, fun ε c hε hc => (hz ε c hε hc).2⟩
  obtain ⟨ε₀, hε₀⟩ := kindEps_wit kind
  obtain ⟨v0, -, -, -, hvB0, -⟩ := hD_vdata ε₀ (max c0D 1) hε₀ (le_max_left _ _)
  have hB0_nn : 0 ≤ B_D 0 := (norm_nonneg _).trans (by simpa using hvB0 0 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩)
  have hB1_nn : 0 ≤ B_D 1 := (norm_nonneg _).trans (by simpa using hvB0 1 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨Cpk, hCpk0, hCpk⟩ := FctPhiKill.norm_phiPQ_le 8 8
  obtain ⟨C1s, hC1s0, h1sCpk⟩ := FctPhiKill.norm_one_sub_phiPQ_le_one_and_tail 8 8 (by norm_num)
  obtain ⟨Ckd, hCkd0, hkd⟩ := phiKill_imag_deriv_le
  obtain ⟨Cd, hCd0, hHG_far_all⟩ := ctHGk_imag_far_deriv_leK kind
  obtain ⟨Cn, Cinv, hCn0, hCinv0, hHG_near_all⟩ := ctHGk_imag_near_boundsK kind
  obtain ⟨cHG, CHG, hcHG, hCHG, _, hHG_left⟩ := KernelBandFacts.band (kind := kind)'''.split('\n')

mid = HEAD[i_setK0:i_hD_conj]
conj_block = HEAD[i_hD_conj:i_hHGc2]
hhg = '''  have hcj : ∀ ζ ∈ closedStrip, ctHGk kind ε (starRingEnd ℂ ζ) = starRingEnd ℂ (ctHGk kind ε ζ) :=
    fun ζ hζ => KernelBandFacts.conj ε hζ
  have hHG_c2 : ContDiffOn ℝ 2 (fun t : ℝ => ctHGk kind ε ((t : ℂ) * Complex.I)) {t : ℝ | t ≠ 0} :=
    (hHG_far_all ε hε).1
  have hHG_far : ∀ t : ℝ, 1 ≤ |t| →
      ‖ctHGk kind ε ((t : ℂ) * Complex.I)‖ ≤ Cd * (1 + |t|) * Real.exp (-(π * |t|)) ∧
      ‖deriv (fun s : ℝ => ctHGk kind ε ((s : ℂ) * Complex.I)) t‖ ≤ Cd * (1 + |t|) * Real.exp (-(π * |t|)) :=
    fun t ht => (hHG_far_all ε hε).2 t ht
  have hHG_near : ∀ t : ℝ, 0 < t → t ≤ 2 →
      ‖ctHGk kind ε ((t : ℂ) * Complex.I)‖ ≤ Cn * t ^ (-(5 / 2 : ℝ)) ∧
      ‖deriv (fun s : ℝ => ctHGk kind ε ((s : ℂ) * Complex.I)) t‖ ≤ Cn * t ^ (-(7 / 2 : ℝ)) ∧
      ‖(ctHGk kind ε ((t : ℂ) * Complex.I))⁻¹‖ ≤ Cinv * t ^ (5 / 2 : ℝ) :=
    fun t ht0 ht2 => hHG_near_all ε hε t ht0 ht2'''.split('\n')

rest = HEAD[i_core:i_end]
# drop the star final #print/guard lines (not in the rest)
text = '\n'.join(header + mid + conj_block + hhg + rest)

subs = [
    (r'\bctHG ε\b', 'ctHGk kind ε'),
    (r'\bfctPhiC K4 ε c\b', 'fctPhiCK kind K4 ε c'),
    (r'\bfctPhiC_zero\]', 'fctPhiC_zeroK kind]'),
    (r'unfold fctPhiC\b(?!K)', 'unfold fctPhiCK'),
    (r'\bfctPsi K4 ε c\b', 'fctPsiK kind K4 ε c'),
    (r'\bfctPsi_eq_integral_of_ne_zero K4 ε c L1 α\b', 'fctPsiK_eq_integral_of_ne_zero kind K4 ε c L1 α'),
    (r'\bfctPsi_conj hD_conj h0 h1\b', 'fctPsiK_conj kind hD_conj hcj h0 h1'),
    (r'\bctHG_conj ε hS\b', 'KernelBandFacts.conj ε hS'),
    (r'\bfctDcompAt K4\b', 'fctDcompAtK kind K4'),
    (r'\bfctDcomp K4 \(fctWarpAlpha h\)', 'fctDcompK kind K4 (fctWarpAlphaK kind h)'),
    (r'\bfctWarpAlpha h\b', 'fctWarpAlphaK kind h'),
    (r'\bfctWarpL1 h\b', 'fctWarpL1K kind h'),
    (r'\bfctWarpKA K4\b', 'fctWarpKAK kind K4'),
    (r'\bfctWarpA K4\b', 'fctWarpAK kind K4'),
    (r'\bfctWarpIntegrand K4\b', 'fctWarpIntegrandK kind K4'),
    (r'\bfctWarpI K4\b', 'fctWarpIK kind K4'),
    (r'\bfctRayW K4\b', 'fctRayWK kind K4'),
    (r'unfold fctWarpKA fctWarpA\b', 'unfold fctWarpKAK fctWarpAK'),
    (r'\brcases hε with rfl \| rfl\b', 'rcases kindEps_disj kind hε with rfl | rfl'),
    (r'\bfctRayW_eq_factor \(K4 := K4\)', 'fctRayW_eq_factorK kind (K4 := K4)'),
    (r'\bfctWarpPair_spec h hε hc_pair\)', 'fctWarpPairK_spec kind h hε hc_pair)'),
    (r'\bFctWarpZero K4 ε c L1 α\b', 'FctWarpZeroK kind K4 ε c L1 α'),
    (r'\n *have hCn0 : 0 ≤ Cn := le_max_of_le_left hCnp0', ''),
]
for a,b in subs:
    text = re.sub(a, b, text)
text += '\n'
open('/home/user/scratch/lane-as1/.work/gen/FctLeftEdgeBoundK.body.lean','w').write(text)
# report residual star-only names
for name in ['ctHG ', 'fctPhiC ', 'fctPsi ', 'fctDcomp ', 'fctDcompAt ', 'fctWarpA ', 'fctWarpKA ', 'fctWarpI ', 'fctWarpL1 ', 'fctWarpAlpha ', 'fctRayW ', 'fctWarpIntegrand ', 'ctHG_', 'fctWarpZero_of_solve', 'abs_fctWarpL1_le ', 'fctDcomp_vdata ', 'FctWarpSolveStmt ']:
    for m in re.finditer(re.escape(name), text):
        ln = text[:m.start()].count('\n')+1
        print('residual', repr(name), 'line', ln, text.split('\n')[ln-1].strip()[:110])
