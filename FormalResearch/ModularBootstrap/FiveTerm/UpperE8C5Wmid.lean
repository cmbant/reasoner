module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Vmid
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Scale
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Scale

/-!
# FIVE-U package E8, part 64: the global width weight `w = (t'/χ̃')² (η (χ^sh)')²` of the comb sum (step C5.2d headline, mid band)

`wMid_weightHyp`: for the cutoff `P_0` (`ν_0` small), `c ≥ c_1`: the global `ScaleHyp` function `t` of `scale_site` (`t a = κ σ̂(χ̃_a)`, `t k = -u_k`)
and for every `P : UpperParams` over `P_0` a global `WeightHyp` function `w` with the SAME constant `C_0` (depending on `P_0` only), such that
`w k = (t'(k)/χ̃'(k))² (η_k (χ^sh)'(k))²` for every integer `max(n_0, 2a_0 - 1) < k ≤ N_split`.  Since `t' = κ σ̂'(χ̃) χ̃'`, this is `ε_{k,u}²`
(`epsU_sq`).  Proof: `vMid_weightHyp` and the log-regularity of `t'`, `χ̃'` (`ScaleHyp` → `logReg_log`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1 UpperE6

lemma scaleHyp_mono {s s1 s2 s3 : ℝ → ℝ} {C D : ℝ} (h : ScaleHyp s s1 s2 s3 C) (hCD : C ≤ D) :
    ScaleHyp s s1 s2 s3 D :=
  ⟨h.c0.trans hCD, h.d0, h.d1, h.d2, h.pos,
    fun a ha => (h.b2 a ha).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (h.pos a ha).le) (by linarith)),
    fun a ha => (h.b3 a ha).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (h.pos a ha).le) (by positivity))⟩

lemma weightHyp_mono {w w1 w2 : ℝ → ℝ} {C D : ℝ} (h : WeightHyp w w1 w2 C) (hCD : C ≤ D) :
    WeightHyp w w1 w2 D :=
  ⟨h.c0.trans hCD, h.d0, h.d1, h.pos,
    fun a ha => (h.b1 a ha).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (h.pos a ha).le) (by linarith)),
    fun a ha => (h.b2 a ha).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (h.pos a ha).le) (by positivity))⟩

theorem wMidOf_weightHyp (D : OuterStrip.UpperDatum) :
    ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ νs → ∃ C0 c1 : ℝ, 0 ≤ C0 ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∃ t t1 t2 t3 : ℝ → ℝ, ScaleHyp t t1 t2 t3 C0 ∧
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) →
        t a = kappaComb * sigmaHatOf D.toOuterTipDatum P0 c (chiTildeOf D.toOuterTipDatum P0 c a)) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c → t k = -uSiteOf D.toOuterTipDatum P0 c k) ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 C0 ∧
        ∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → (k : ℝ) ≤ (Nsplit P0 c : ℝ) →
          w (k : ℝ) = (t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P0 c) (k : ℝ)) ^ 2 *
            (OuterStrip.etaOf D P c k * xj1Of D.toOuterStripDatum P0 c (k : ℝ)) ^ 2 := by
  obtain ⟨a0, ha0, νv, hνv, hv⟩ := vMidOf_weightHyp D
  have hk := kTip_pos
  refine ⟨a0, ha0, min νv (kTip / 16), lt_min hνv (by positivity), fun P0 hν => ?_⟩
  have hν1 : P0.ν0 ≤ νv := hν.trans (min_le_left _ _)
  have hν16 : P0.ν0 ≤ kTip / 16 := hν.trans (min_le_right _ _)
  obtain ⟨Cv, c1v, hCv, hc1v, hvc⟩ := hv P0 hν1
  obtain ⟨C0t, c1t, hc1t, hts⟩ := scale_siteOf D.toOuterTipDatum P0 hν16
  obtain ⟨C0c, c1c, hc1c, hcs⟩ := chiTildeOf_scaleHyp D.toOuterTipDatum P0 (by linarith)
  set LV : ℝ := Cv + Cv ^ 2 with hLV
  set Lt : ℝ := C0t + C0t ^ 2 with hLt
  set Lc : ℝ := C0c + C0c ^ 2 with hLc
  have hC0t : 0 ≤ C0t := by
    obtain ⟨t, t1, t2, t3, hS, -⟩ := hts (max c1t c1c) (le_max_left _ _)
    exact hS.c0
  have hC0c : 0 ≤ C0c := (hcs (max c1t c1c) (le_max_right _ _)).c0
  set L : ℝ := (LV + |(2 : ℝ)| * Lt) + |(-2 : ℝ)| * Lc with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨max C0t (L + L ^ 2), max (max c1v c1t) c1c, le_trans hC0t (le_max_left _ _),
    le_trans hc1v ((le_max_left _ _).trans (le_max_left _ _)), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcv, hct⟩, hcc⟩ := hc
  obtain ⟨t, t1, t2, t3, hS, hts1, hts2⟩ := hts c hct
  have hsc := hcs c hcc
  refine ⟨t, t1, t2, t3, scaleHyp_mono hS (le_max_left _ _), hts1, hts2, fun P hP => ?_⟩
  obtain ⟨V, V1, V2, hV, hVk⟩ := hvc c hcv P hP
  have hVlog := logReg_log (f := V) (f1 := V1) (f2 := V2) (C := Cv) hV.d0 hV.d1 hV.pos hV.b1 hV.b2
  have hlt := logReg_log (f := t1) (f1 := t2) (f2 := t3) (C := C0t) hS.d1 hS.d2 hS.pos hS.b2 hS.b3
  have hlc := logReg_log (f := deriv (chiTildeOf D.toOuterTipDatum P0 c))
    (f1 := deriv (deriv (chiTildeOf D.toOuterTipDatum P0 c)))
    (f2 := deriv (deriv (deriv (chiTildeOf D.toOuterTipDatum P0 c)))) (C := C0c) hsc.d1 hsc.d2 hsc.pos hsc.b2 hsc.b3
  have hLL := (hVlog.add (hlt.const_mul 2)).add (hlc.const_mul (-2))
  have hw := hLL.exp_weight
  refine ⟨_, _, _, weightHyp_mono hw (le_max_right _ _), fun k hk1 hk2 hkN => ?_⟩
  have hk1' : (1 : ℝ) ≤ k := by linarith only [ha0, hk2]
  have h1 := hS.pos (k : ℝ) hk1'
  have h2 := hsc.pos (k : ℝ) hk1'
  have h3 := hV.pos (k : ℝ) hk1'
  show Real.exp (Real.log (V (k : ℝ)) + 2 * Real.log (t1 (k : ℝ)) +
      (-2) * Real.log (deriv (chiTildeOf D.toOuterTipDatum P0 c) (k : ℝ))) = _
  have e : Real.log (V (k : ℝ)) + 2 * Real.log (t1 (k : ℝ)) +
        (-2) * Real.log (deriv (chiTildeOf D.toOuterTipDatum P0 c) (k : ℝ)) =
      Real.log ((t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P0 c) (k : ℝ)) ^ 2 * V (k : ℝ)) := by
    rw [Real.log_mul (by positivity) h3.ne', Real.log_pow, Real.log_div h1.ne' h2.ne']
    push_cast
    ring
  rw [e, Real.exp_log (by positivity), hVk k hk1 hk2 hkN]

/-- **`ε_{k,u}^{(D)}` against the scale and the weight**. -/
theorem epsUOf_eq (D : OuterStrip.UpperDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ (t t1 t2 t3 : ℝ → ℝ) (C0 : ℝ), ScaleHyp t t1 t2 t3 C0 →
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) →
        t a = kappaComb * sigmaHatOf D.toOuterTipDatum P0 c (chiTildeOf D.toOuterTipDatum P0 c a)) →
      ∀ P : UpperParams, P.toCutoffParams = P0 → ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P0 c →
        epsUOf D P c k = t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P0 c) (k : ℝ) *
          (OuterStrip.etaOf D P c k * xj1Of D.toOuterStripDatum P0 c (k : ℝ)) := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivsOf D.toOuterTipDatum P0 hν
  obtain ⟨C0c, c1c, hc1c, hcs⟩ := chiTildeOf_scaleHyp D.toOuterTipDatum P0 hν
  obtain ⟨Cx, c1x, hCx, hc1x, hlog⟩ := tilde_log_derivOf D.toOuterTipDatum P0 hν
  have hν0 := P0.ν0_pos
  refine ⟨max (max (max c1t c1c) c1x) (2 / P0.ν0), le_trans hc1t ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc t t1 t2 t3 C0 hS ht P hP k hk2 hkN => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hct, hcc⟩, hcx⟩, hcN⟩ := hc
  subst hP
  obtain ⟨u1, u2, u3, hCh, -⟩ := htd c hct
  have hsc := hcs c hcc
  have hN := (nsplit_ge P.toCutoffParams hcN).1
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk2N' : (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hkN
  have hx : xiStar < chiTildeOf D.toOuterTipDatum P.toCutoffParams c k := (hlog c hcx k (by linarith)).1
  have hσ : HasDerivAt (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
      (u1 (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) / lam c)
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) := (hCh _ hx).1.div_const (lam c)
  have hχ := hsc.d0 (k : ℝ) (by linarith)
  have hcomp := (hσ.comp (k : ℝ) hχ).const_mul kappaComb
  have ht1 := (hS.d0 (k : ℝ) (by linarith))
  have hcw : HasDerivWithinAt t (kappaComb * (u1 (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) / lam c *
      deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ)))
      (Icc (1 : ℝ) (2 * (Nsplit P.toCutoffParams c : ℝ))) (k : ℝ) :=
    hcomp.hasDerivWithinAt.congr (fun a ha => ht a ha.1 ha.2) (ht (k : ℝ) (by linarith) hk2N')
  have hu := (uniqueDiffOn_Icc (by linarith) (k : ℝ) ⟨by linarith, hk2N'⟩).eq_deriv _ ht1.hasDerivWithinAt hcw
  have hpos := hsc.pos (k : ℝ) (by linarith)
  have hder : deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) =
      u1 (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) / lam c := hσ.deriv
  unfold epsUOf OuterStrip.epsPrimeOf xj1Of
  rw [ite_eq_left ⟨hk2, hkN⟩, hu, hder, div_eq_mul_inv]
  field_simp

/-- **C5.2 headline (mid band) over `D : UpperDatum`**. -/
theorem width_weight_midOf (D : OuterStrip.UpperDatum) :
    ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ νs → ∃ C0 c1 : ℝ, 0 ≤ C0 ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∃ t t1 t2 t3 : ℝ → ℝ, ScaleHyp t t1 t2 t3 C0 ∧
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) →
        t a = kappaComb * sigmaHatOf D.toOuterTipDatum P0 c (chiTildeOf D.toOuterTipDatum P0 c a)) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c → t k = -uSiteOf D.toOuterTipDatum P0 c k) ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 C0 ∧
        ∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → (k : ℝ) ≤ (Nsplit P0 c : ℝ) → w (k : ℝ) = epsUOf D P c k ^ 2 := by
  obtain ⟨a0, ha0, νs, hνs, h⟩ := wMidOf_weightHyp D
  have hk := kTip_pos
  refine ⟨a0, ha0, min νs (kTip / 16), lt_min hνs (by positivity), fun P0 hν => ?_⟩
  have hν1 : P0.ν0 ≤ νs := hν.trans (min_le_left _ _)
  have hν10 : P0.ν0 ≤ kTip / 10 := by have := hν.trans (min_le_right _ _); linarith only [this, hk]
  obtain ⟨C0, c1, hC0, hc1, hc⟩ := h P0 hν1
  obtain ⟨c1e, hc1e, he⟩ := epsUOf_eq D P0 hν10
  refine ⟨C0, max c1 c1e, hC0, le_trans hc1 (le_max_left _ _), fun c hcc => ?_⟩
  simp only [max_le_iff] at hcc
  obtain ⟨t, t1, t2, t3, hS, hts1, hts2, hw⟩ := hc c hcc.1
  refine ⟨t, t1, t2, t3, hS, hts1, hts2, fun P hP => ?_⟩
  obtain ⟨w, w1, w2, hW, hwk⟩ := hw P hP
  refine ⟨w, w1, w2, hW, fun k hk1 hk2 hkN => ?_⟩
  have hk2' : (2 : ℝ) ≤ k := by linarith only [ha0, hk2]
  have hkn : 2 ≤ k := by exact_mod_cast hk2'
  have hkN'' : k ≤ Nsplit P0 c := by exact_mod_cast hkN
  have hkN' : k ≤ 2 * Nsplit P0 c := by omega
  rw [hwk k hk1 hk2 hkN, he c hcc.2 t t1 t2 t3 C0 hS hts1 P hP k hkn hkN']
  ring

theorem wMid_weightHyp : ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ νs → ∃ C0 c1 : ℝ, 0 ≤ C0 ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∃ t t1 t2 t3 : ℝ → ℝ, ScaleHyp t t1 t2 t3 C0 ∧
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) → t a = kappaComb * sigmaHat P0 c (chiTilde P0 c a)) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c → t k = -uSite P0 c k) ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 C0 ∧
        ∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → (k : ℝ) ≤ (Nsplit P0 c : ℝ) →
          w (k : ℝ) = (t1 (k : ℝ) / deriv (chiTilde P0 c) (k : ℝ)) ^ 2 * (eta P c k * xj1 P0 c (k : ℝ)) ^ 2 := by
  obtain ⟨a0, ha0, νv, hνv, hv⟩ := vMid_weightHyp
  have hk := kTip_pos
  refine ⟨a0, ha0, min νv (kTip / 16), lt_min hνv (by positivity), fun P0 hν => ?_⟩
  have hν1 : P0.ν0 ≤ νv := hν.trans (min_le_left _ _)
  have hν16 : P0.ν0 ≤ kTip / 16 := hν.trans (min_le_right _ _)
  obtain ⟨Cv, c1v, hCv, hc1v, hvc⟩ := hv P0 hν1
  obtain ⟨C0t, c1t, hc1t, hts⟩ := scale_site P0 hν16
  obtain ⟨C0c, c1c, hc1c, hcs⟩ := chiTilde_scaleHyp P0 (by linarith)
  set LV : ℝ := Cv + Cv ^ 2 with hLV
  set Lt : ℝ := C0t + C0t ^ 2 with hLt
  set Lc : ℝ := C0c + C0c ^ 2 with hLc
  have hC0t : 0 ≤ C0t := by
    obtain ⟨t, t1, t2, t3, hS, -⟩ := hts (max c1t c1c) (le_max_left _ _)
    exact hS.c0
  have hC0c : 0 ≤ C0c := (hcs (max c1t c1c) (le_max_right _ _)).c0
  set L : ℝ := (LV + |(2 : ℝ)| * Lt) + |(-2 : ℝ)| * Lc with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨max C0t (L + L ^ 2), max (max c1v c1t) c1c, le_trans hC0t (le_max_left _ _),
    le_trans hc1v ((le_max_left _ _).trans (le_max_left _ _)), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcv, hct⟩, hcc⟩ := hc
  obtain ⟨t, t1, t2, t3, hS, hts1, hts2⟩ := hts c hct
  have hsc := hcs c hcc
  refine ⟨t, t1, t2, t3, scaleHyp_mono hS (le_max_left _ _), hts1, hts2, fun P hP => ?_⟩
  obtain ⟨V, V1, V2, hV, hVk⟩ := hvc c hcv P hP
  have hVlog := logReg_log (f := V) (f1 := V1) (f2 := V2) (C := Cv) hV.d0 hV.d1 hV.pos hV.b1 hV.b2
  have hlt := logReg_log (f := t1) (f1 := t2) (f2 := t3) (C := C0t) hS.d1 hS.d2 hS.pos hS.b2 hS.b3
  have hlc := logReg_log (f := deriv (chiTilde P0 c)) (f1 := deriv (deriv (chiTilde P0 c)))
    (f2 := deriv (deriv (deriv (chiTilde P0 c)))) (C := C0c) hsc.d1 hsc.d2 hsc.pos hsc.b2 hsc.b3
  have hLL := (hVlog.add (hlt.const_mul 2)).add (hlc.const_mul (-2))
  have hw := hLL.exp_weight
  refine ⟨_, _, _, weightHyp_mono hw (le_max_right _ _), fun k hk1 hk2 hkN => ?_⟩
  have hk1' : (1 : ℝ) ≤ k := by linarith only [ha0, hk2]
  have h1 := hS.pos (k : ℝ) hk1'
  have h2 := hsc.pos (k : ℝ) hk1'
  have h3 := hV.pos (k : ℝ) hk1'
  show Real.exp (Real.log (V (k : ℝ)) + 2 * Real.log (t1 (k : ℝ)) + (-2) * Real.log (deriv (chiTilde P0 c) (k : ℝ))) = _
  have e : Real.log (V (k : ℝ)) + 2 * Real.log (t1 (k : ℝ)) + (-2) * Real.log (deriv (chiTilde P0 c) (k : ℝ)) =
      Real.log ((t1 (k : ℝ) / deriv (chiTilde P0 c) (k : ℝ)) ^ 2 * V (k : ℝ)) := by
    rw [Real.log_mul (by positivity) h3.ne', Real.log_pow, Real.log_div h1.ne' h2.ne']
    push_cast
    ring
  rw [e, Real.exp_log (by positivity), hVk k hk1 hk2 hkN]

/-- **`ε_{k,u}` against the scale and the weight**: if `t a = κ σ̂(χ̃_a)` on `[1, 2N]`, then for `2 ≤ k ≤ N`
`ε_{k,u} = (t'(k)/χ̃'(k)) · η_k (χ^sh)'(k)`. -/
theorem epsU_eq (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ (t t1 t2 t3 : ℝ → ℝ) (C0 : ℝ), ScaleHyp t t1 t2 t3 C0 →
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) → t a = kappaComb * sigmaHat P0 c (chiTilde P0 c a)) →
      ∀ P : UpperParams, P.toCutoffParams = P0 → ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P0 c →
        epsU P c k = t1 (k : ℝ) / deriv (chiTilde P0 c) (k : ℝ) * (eta P c k * xj1 P0 c (k : ℝ)) := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivs P0 hν
  obtain ⟨C0c, c1c, hc1c, hcs⟩ := chiTilde_scaleHyp P0 hν
  obtain ⟨Cx, c1x, hCx, hc1x, hlog⟩ := tilde_log_deriv P0 hν
  have hν0 := P0.ν0_pos
  refine ⟨max (max (max c1t c1c) c1x) (2 / P0.ν0), le_trans hc1t ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc t t1 t2 t3 C0 hS ht P hP k hk2 hkN => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hct, hcc⟩, hcx⟩, hcN⟩ := hc
  subst hP
  obtain ⟨u1, u2, u3, hCh, -⟩ := htd c hct
  have hsc := hcs c hcc
  have hN := (nsplit_ge P.toCutoffParams hcN).1
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk2N' : (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hkN
  have hx : xiStar < chiTilde P.toCutoffParams c k := (hlog c hcx k (by linarith)).1
  have hσ : HasDerivAt (sigmaHat P.toCutoffParams c) (u1 (chiTilde P.toCutoffParams c k) / lam c)
      (chiTilde P.toCutoffParams c k) := (hCh _ hx).1.div_const (lam c)
  have hχ := hsc.d0 (k : ℝ) (by linarith)
  have hcomp := (hσ.comp (k : ℝ) hχ).const_mul kappaComb
  have ht1 := (hS.d0 (k : ℝ) (by linarith))
  have hcw : HasDerivWithinAt t (kappaComb * (u1 (chiTilde P.toCutoffParams c k) / lam c *
      deriv (chiTilde P.toCutoffParams c) (k : ℝ))) (Icc (1 : ℝ) (2 * (Nsplit P.toCutoffParams c : ℝ))) (k : ℝ) :=
    hcomp.hasDerivWithinAt.congr (fun a ha => ht a ha.1 ha.2) (ht (k : ℝ) (by linarith) hk2N')
  have hu := (uniqueDiffOn_Icc (by linarith) (k : ℝ) ⟨by linarith, hk2N'⟩).eq_deriv _ ht1.hasDerivWithinAt hcw
  have hpos := hsc.pos (k : ℝ) (by linarith)
  have hder : deriv (sigmaHat P.toCutoffParams c) (chiTilde P.toCutoffParams c k) =
      u1 (chiTilde P.toCutoffParams c k) / lam c := hσ.deriv
  unfold epsU epsPrime xj1 
  rw [ite_eq_left ⟨hk2, hkN⟩, hu, hder, div_eq_mul_inv]
  field_simp

/-- **C5.2 headline (mid band)**: global `ScaleHyp`/`WeightHyp` functions `t`, `w` with a common constant `C_0` (depending on `P_0` only) such that
`t k = -u_k` and `w k = ε_{k,u}²` for every integer `max(n_0, 2a_0 - 1) < k ≤ N_split`. -/
theorem width_weight_mid : ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ νs → ∃ C0 c1 : ℝ, 0 ≤ C0 ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∃ t t1 t2 t3 : ℝ → ℝ, ScaleHyp t t1 t2 t3 C0 ∧
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) → t a = kappaComb * sigmaHat P0 c (chiTilde P0 c a)) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c → t k = -uSite P0 c k) ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 C0 ∧
        ∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → (k : ℝ) ≤ (Nsplit P0 c : ℝ) → w (k : ℝ) = epsU P c k ^ 2 := by
  obtain ⟨a0, ha0, νs, hνs, h⟩ := wMid_weightHyp
  have hk := kTip_pos
  refine ⟨a0, ha0, min νs (kTip / 16), lt_min hνs (by positivity), fun P0 hν => ?_⟩
  have hν1 : P0.ν0 ≤ νs := hν.trans (min_le_left _ _)
  have hν10 : P0.ν0 ≤ kTip / 10 := by have := hν.trans (min_le_right _ _); linarith only [this, hk]
  obtain ⟨C0, c1, hC0, hc1, hc⟩ := h P0 hν1
  obtain ⟨c1e, hc1e, he⟩ := epsU_eq P0 hν10
  refine ⟨C0, max c1 c1e, hC0, le_trans hc1 (le_max_left _ _), fun c hcc => ?_⟩
  simp only [max_le_iff] at hcc
  obtain ⟨t, t1, t2, t3, hS, hts1, hts2, hw⟩ := hc c hcc.1
  refine ⟨t, t1, t2, t3, hS, hts1, hts2, fun P hP => ?_⟩
  obtain ⟨w, w1, w2, hW, hwk⟩ := hw P hP
  refine ⟨w, w1, w2, hW, fun k hk1 hk2 hkN => ?_⟩
  have hk2' : (2 : ℝ) ≤ k := by linarith only [ha0, hk2]
  have hkn : 2 ≤ k := by exact_mod_cast hk2'
  have hkN'' : k ≤ Nsplit P0 c := by exact_mod_cast hkN
  have hkN' : k ≤ 2 * Nsplit P0 c := by omega
  rw [hwk k hk1 hk2 hkN, he c hcc.2 t t1 t2 t3 C0 hS hts1 P hP k hkn hkN']
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.wMid_weightHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wMid_weightHyp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.epsU_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epsU_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.width_weight_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms width_weight_mid

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
