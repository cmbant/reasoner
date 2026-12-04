module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5QSig

/-!
# FIVE-U package E8, part 61: the correction sums `S_1`, `S_2` of the mid-band height are `WOn` (step C5.2d)

`S1v c a = a^{-2} + c^{-1/3} a^{-2/3} + λ a^{-1/3} + c^{-1} log c` and
`S2v P c a = c^{-2/3} τ_reg(a(χ̃_a)) a^{-2/3} + c^{-4/3} a^{1/3} + c^{-5/3} a^{2/3} + c^{-2} a`
(the literal brackets of `coshm1` with `k` replaced by the real index `a`).  `s1_wOn`: `WOn A (S1v c)` with a constant independent of `A, c`
(`c > 1`); `tauA_wOn`, `s2_wOn`: `τ_reg(a(χ̃_a))` and `S2v` are `WOn (3N)`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open OuterStrip UpperDesign UpperE1 FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- The identity `a ↦ a` is `WOn` with constant `1`. -/
lemma wOn_id (A : ℝ) : WOn A (fun a => a) 1 :=
  ⟨fun _ => 1, fun _ => 0, ⟨zero_le_one, fun a _ _ => hasDerivAt_id a, fun a _ _ => hasDerivAt_const a (1 : ℝ),
    fun a ha _ => by linarith, fun a ha _ => by
      have : (0 : ℝ) < a := by linarith
      rw [abs_one, le_div_iff₀ this], fun a ha _ => by
      have : (0 : ℝ) < a := by linarith
      simp only [abs_zero]; positivity⟩⟩

/-- `a^p` is `WOn` with a constant depending on `p` only. -/
lemma wOn_rpow_id (A p : ℝ) : WOn A (fun a => a ^ p) (|p| * 1 + |p| * |p - 1| * 1 ^ 2 + |p| * 1) :=
  (wOn_id A).rpow p

/-- `S_1` of the mid-band height at real index. -/
noncomputable def S1v (c a : ℝ) : ℝ :=
  a ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) + lam c * a ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c

/-- `S_2` of the mid-band height at real index over `D : OuterTipDatum`. -/
noncomputable def S2vOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (c a : ℝ) : ℝ :=
  c ^ (-(2 / 3) : ℝ) * tauReg P c (aOfX (chiTildeOf D P c a)) * a ^ (-(2 / 3) : ℝ) +
    c ^ (-(4 / 3) : ℝ) * a ^ (1 / 3 : ℝ) + c ^ (-(5 / 3) : ℝ) * a ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * a

/-- `S_2` of the mid-band height at real index. -/
noncomputable def S2v (P : CutoffParams) (c a : ℝ) : ℝ :=
  c ^ (-(2 / 3) : ℝ) * tauReg P c (aOfX (chiTilde P c a)) * a ^ (-(2 / 3) : ℝ) +
    c ^ (-(4 / 3) : ℝ) * a ^ (1 / 3 : ℝ) + c ^ (-(5 / 3) : ℝ) * a ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * a

lemma S2vOf_virasoro_fun (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    S2vOf virasoroOuterTipDatum P c = S2v P c := by
  funext a; unfold S2vOf S2v; rw [UpperE6.chiTildeOf_virasoro_fun P hc]

/-- **`S_1` is `WOn`.** -/
theorem s1_wOn : ∃ K : ℝ, 0 ≤ K ∧ ∀ A c : ℝ, 1 < c → WOn A (S1v c) K := by
  set K1 : ℝ := |(-2 : ℝ)| * 1 + |(-2 : ℝ)| * |(-2 : ℝ) - 1| * 1 ^ 2 + |(-2 : ℝ)| * 1 with hK1
  set K2 : ℝ := |(-(2 / 3) : ℝ)| * 1 + |(-(2 / 3) : ℝ)| * |(-(2 / 3) : ℝ) - 1| * 1 ^ 2 + |(-(2 / 3) : ℝ)| * 1 with hK2
  set K3 : ℝ := |(-(1 / 3) : ℝ)| * 1 + |(-(1 / 3) : ℝ)| * |(-(1 / 3) : ℝ) - 1| * 1 ^ 2 + |(-(1 / 3) : ℝ)| * 1 with hK3
  refine ⟨max (max K1 K2) (max K3 0), by positivity, fun A c hc => ?_⟩
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hlog : 0 < c ^ (-1 : ℝ) * Real.log c :=
    mul_pos (Real.rpow_pos_of_pos hc0 _) (Real.log_pos hc)
  have e1 := wOn_rpow_id A (-2)
  have e2 := (wOn_rpow_id A (-(2 / 3))).const_mul (c ^ (-(1 / 3) : ℝ)) (Real.rpow_pos_of_pos hc0 _)
  have e3 := (wOn_rpow_id A (-(1 / 3))).const_mul (lam c) hlam0
  have e4 := WOn.const A hlog
  exact ((e1.add e2).add (e3.add e4)).mono (by rfl) |>.congr_pos fun a _ => by unfold S1v; ring

/-- **`τ_reg(a(χ̃_a^{(D)}))` is `WOn (3N)`.** -/
theorem tauAOf_wOn (D : OuterStrip.OuterTipDatum) :
    ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    WOn (3 * (Nsplit P c : ℝ)) (fun a => tauReg P c (aOfX (chiTildeOf D P c a))) K := by
  obtain ⟨r, δ0, Cσ, hr, hδ0, hCσ, hσ⟩ := sigma_regX
  have hk := kTip_pos
  refine ⟨min (kTip / 16) (kTip / 3 * (2 * r / 5) ^ (3 / 2 : ℝ)), lt_min (by positivity) (by positivity), fun P hν => ?_⟩
  have hν16 : P.ν0 ≤ kTip / 16 := hν.trans (min_le_left _ _)
  have hν0 := P.ν0_pos
  have hνr : 5 / 2 * (3 * P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ r := nu_window hr hν0 (hν.trans (min_le_right _ _))
  obtain ⟨c1w, hc1w, hw⟩ := chiTildeOf_window D P hν16
  obtain ⟨c1m, hc1m, hm⟩ := chiTildeOf_mono D P (by linarith)
  obtain ⟨K, c1c, hK, hc1c, hc⟩ := chiTildeOf_comp D P (by linarith)
  have hKδ := P.Kδ_pos
  set Kf := 3 * Cσ with hKf
  set Kg := Kf * K + Kf * K ^ 2 + Kf * K with hKg
  have hKg0 : 0 ≤ Kg := by positivity
  refine ⟨Kg, max (max (max c1w c1m) (max c1c (2 / P.ν0))) ((2 * P.Kδ / δ0) ^ 2 + 2), hKg0, ?_, fun c hcc => ?_⟩
  · exact le_trans hc1w (le_trans ((le_max_left _ _).trans (le_max_left _ _)) (le_max_left _ _))
  simp only [max_le_iff] at hcc
  obtain ⟨⟨⟨hcw, hcm⟩, hcc1, hcN⟩, hcδ⟩ := hcc
  have hc1 : 1 < c := by nlinarith only [hcδ, sq_nonneg (2 * P.Kδ / δ0)]
  have hc0 : 0 < c := by linarith
  have hδp := delta_pos P hc1
  have hδl : delta P c < δ0 := by
    have h1 := delta_le P hc1.le
    have h2 : 2 * P.Kδ / δ0 < √c := by
      apply Real.lt_sqrt_of_sq_lt
      linarith only [hcδ]
    have h3 : 2 * P.Kδ / √c < δ0 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.2 hc0)]
      rw [div_lt_iff₀ hδ0] at h2
      linarith only [h2]
    linarith only [h1, h3]
  obtain ⟨hmono, hxi⟩ := hm c hcm
  set u1 := chiTildeOf D P c 1 - xiStar with hu1
  have hu1p : 0 < u1 := sub_pos.2 (hxi 1 le_rfl)
  have hf := (hσ (delta P c) hδp hδl).toWeightOn hr (r / u1)
  have hg : WOn (3 * (Nsplit P c : ℝ)) (fun a => sigmaDelta (delta P c) (aOfX (chiTildeOf D P c a))) Kg := by
    have := hc c hcc1 (3 * (Nsplit P c : ℝ)) (r / u1) r (3 * Cσ) (fun s => sigmaDelta (delta P c) (aOfX (xiStar + r / s)))
      hr (div_pos hr hu1p) ⟨_, _, hf⟩ (fun a ha haN => ⟨?_, ?_⟩)
    · refine this.congr_pos fun a _ => ?_
      rw [div_div_cancel₀ hr.ne', add_sub_cancel]
    · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hr.ne']
      exact sub_le_sub_right (hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ha) ha) _
    · exact (hw c hcw a ha haN).trans hνr
  exact (hg.const_mul (c ^ (1 / 3 : ℝ)) (Real.rpow_pos_of_pos hc0 _)).congr_pos fun a _ => by unfold tauReg; rfl

/-- **`S_2^{(D)}` is `WOn (3N)`.** -/
theorem s2Of_wOn (D : OuterStrip.OuterTipDatum) :
    ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    WOn (3 * (Nsplit P c : ℝ)) (S2vOf D P c) K := by
  obtain ⟨νs, hνs, h⟩ := tauAOf_wOn D
  refine ⟨νs, hνs, fun P hν => ?_⟩
  obtain ⟨Kt, c1, hKt, hc1, hc⟩ := h P hν
  set K2 : ℝ := |(-(2 / 3) : ℝ)| * 1 + |(-(2 / 3) : ℝ)| * |(-(2 / 3) : ℝ) - 1| * 1 ^ 2 + |(-(2 / 3) : ℝ)| * 1 with hK2
  set K3 : ℝ := |(1 / 3 : ℝ)| * 1 + |(1 / 3 : ℝ)| * |(1 / 3 : ℝ) - 1| * 1 ^ 2 + |(1 / 3 : ℝ)| * 1 with hK3
  set K4 : ℝ := |(2 / 3 : ℝ)| * 1 + |(2 / 3 : ℝ)| * |(2 / 3 : ℝ) - 1| * 1 ^ 2 + |(2 / 3 : ℝ)| * 1 with hK4
  refine ⟨max (max (max (Kt + K2 + 2 * Kt * K2) K3) K4) 1, c1, by positivity, hc1, fun c hcc => ?_⟩
  have hc0 : 0 < c := by linarith
  have e1 := ((hc c hcc).const_mul (c ^ (-(2 / 3) : ℝ)) (Real.rpow_pos_of_pos hc0 _)).mul (wOn_rpow_id (3 * (Nsplit P c : ℝ)) (-(2 / 3)))
  have e2 := (wOn_rpow_id (3 * (Nsplit P c : ℝ)) (1 / 3)).const_mul (c ^ (-(4 / 3) : ℝ)) (Real.rpow_pos_of_pos hc0 _)
  have e3 := (wOn_rpow_id (3 * (Nsplit P c : ℝ)) (2 / 3)).const_mul (c ^ (-(5 / 3) : ℝ)) (Real.rpow_pos_of_pos hc0 _)
  have e4 := (wOn_id (3 * (Nsplit P c : ℝ))).const_mul (c ^ (-2 : ℝ)) (Real.rpow_pos_of_pos hc0 _)
  exact (((e1.add e2).add e3).add e4).mono (by rfl) |>.congr_pos fun a _ => by unfold S2vOf; ring

/-- **`τ_reg(a(χ̃_a))` is `WOn (3N)`.** -/
theorem tauA_wOn : ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    WOn (3 * (Nsplit P c : ℝ)) (fun a => tauReg P c (aOfX (chiTilde P c a))) K := by
  obtain ⟨νs, hνs, h⟩ := tauAOf_wOn virasoroOuterTipDatum
  refine ⟨νs, hνs, fun P hν => ?_⟩
  obtain ⟨K, c1, hK, hc1, hc⟩ := h P hν
  refine ⟨K, c1, hK, hc1, fun c hcc => ?_⟩
  have hfun := UpperE6.chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  simpa only [hfun] using hc c hcc

/-- **`S_2` is `WOn (3N)`.** -/
theorem s2_wOn : ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    WOn (3 * (Nsplit P c : ℝ)) (S2v P c) K := by
  obtain ⟨νs, hνs, h⟩ := s2Of_wOn virasoroOuterTipDatum
  refine ⟨νs, hνs, fun P hν => ?_⟩
  obtain ⟨K, c1, hK, hc1, hc⟩ := h P hν
  refine ⟨K, c1, hK, hc1, fun c hcc => ?_⟩
  simpa only [S2vOf_virasoro_fun P (by linarith)] using hc c hcc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.s1_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s1_wOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.tauA_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauA_wOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.s2_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s2_wOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
