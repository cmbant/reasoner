module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperD1

/-!
# FIVE-U package E1, the taper derivative clauses (Lemma C11 (1))

`taper_deriv : E1TaperDeriv`: for `1 ≤ a ≤ 2N_split`, `χ̃' ≥ 0`, `|χ̃'/χ^sh' - 1| ≤ C(a^{-2} + c^{-2/3} a^{-4/3})`,
`|χ̃''| ≤ C χ̃'/a`, `|χ̃'''| ≤ C χ̃'/a²`, uniformly in `P_0` with `ν_0 ≤ k_tip/10`.  Proof: `χ̃ = τ̂^{-1} ∘ S` on an open set
(`tilde_derivs`), the jet of `S` is controlled by `S_sizes`, `e_bound` and `G_sharp`, and the lower radius bound
`rtilde_lower` makes the weighted bounds on `t_2, t_3` of `τ̂'` uniform (`t23_bound`, `t1_lip`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- **Taper derivative clauses** (`E1`, ninth conjunct, orders `1, 2, 3`) over `D : OuterTipDatum`, the statement of
`E1TaperDeriv` with `χ̃, χ^sh` built from `D`. -/
def E1TaperDerivOf (D : OuterTipDatum) : Prop :=
  ∀ P0 : CutoffParams, P0.ν0 ≤ kTip / 10 → ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) →
      0 ≤ deriv (chiTildeOf D P0 c) a ∧
      |deriv (chiTildeOf D P0 c) a / deriv (chiShOf D.toOuterStripDatum P0 c) a - 1| ≤
          C * (a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ)) ∧
      |deriv (deriv (chiTildeOf D P0 c)) a| ≤ C * deriv (chiTildeOf D P0 c) a / a ∧
      |deriv (deriv (deriv (chiTildeOf D P0 c))) a| ≤ C * deriv (chiTildeOf D P0 c) a / a ^ 2

/-- **Taper derivative clauses** over `D : OuterTipDatum`.  Class: proved. -/
theorem taper_derivOf (D : OuterTipDatum) : E1TaperDerivOf D := by
  intro P hν
  obtain ⟨B, Kw, hB, hKw, c1T, hc1T, hT⟩ := tilde_derivsOf D P hν
  obtain ⟨Lc, Cc, hLc, hCc, c1S, hc1S, hSs⟩ := S_sizesOf D P hB hKw
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  obtain ⟨Cz, hCz, c1z, hc1z, hz⟩ := taperOf_zeroth D P hν
  obtain ⟨Ce, hCe, c1e, hc1e, he⟩ := e_boundOf D P
  obtain ⟨Kr, hKr, c1r, hc1r, hrl⟩ := rtildeOf_lower D P
  obtain ⟨c1q, hc1q, hq⟩ := rc_quantileOf D.toOuterStripDatum P (Kw + 1)
  obtain ⟨c1R, hc1R, hR⟩ := S_rangeOf D P
  obtain ⟨cL, hcL, hL1⟩ := lam_mul_large 1
  obtain ⟨c1j, hc1j, hj⟩ := chiShOf_jet D.toOuterStripDatum P
  have hk := kTip_pos
  have hKm : 1 ≤ max K Kr := le_trans hK (le_max_left _ _)
  set Km : ℝ := max K Kr with hKmdef
  set Bt : ℝ := B * (1 + Km ^ 2 + Km ^ 3) with hBtdef
  have hB0 : 0 ≤ B := by linarith
  have hKm0 : 0 < Km := by linarith
  have hBt0 : 0 ≤ Bt := by positivity
  have hBt2 : B * (1 + Km ^ 2) ≤ Bt := by
    rw [hBtdef]; exact mul_le_mul_of_nonneg_left (by nlinarith only [pow_pos hKm0 3]) hB0
  have hBt3 : B * (1 + Km ^ 3) ≤ Bt := by
    rw [hBtdef]; exact mul_le_mul_of_nonneg_left (by nlinarith only [pow_pos hKm0 2]) hB0
  set C1 : ℝ := 2 * (Bt * Cz) + 2 * (K * Ce) with hC1
  set C2 : ℝ := 4 * Bt * Cc + Cc with hC2
  set C3 : ℝ := Cc ^ 2 * (8 * Bt + 48 * Bt ^ 2) + 12 * Cc ^ 2 * Bt + Cc with hC3
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hC30 : 0 ≤ C3 := by positivity
  refine ⟨C1 + C2 + C3 + 1, by positivity,
    max (max (max (max c1T c1S) (max c1x c1z)) (max (max c1e c1r) (max c1q c1R))) (max cL c1j), ?_,
    fun c hc a ha haN => ?_⟩
  · exact le_trans hc1T (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_max_left _ _))))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcT, hcS⟩, hcx, hcz⟩, ⟨hce, hcr⟩, hcq, hcR⟩, hcL, hcj⟩ := hc
  have hc0 : 0 < c := by linarith [hc1T]
  have ha0 : 0 < a := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  -- `a ≤ k_tip c / 4`
  have hac : a ≤ kTip / 4 * c := by
    have hν0 := P.ν0_pos
    have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    have h1 : P.ν0 * c ≤ kTip / 10 * c := mul_le_mul_of_nonneg_right hν hc0.le
    nlinarith only [haN, hNle, h1, hk, hc0]
  -- the scale
  have hε0 : 0 < epsA c a := epsA_pos hc0 ha0
  have hε1 : epsA c a ≤ 1 := by linarith [epsA_le hc0 ha0 hac]
  have hcε : 1 ≤ c * epsA c a := one_le_c_mul_epsA hc0 ha (hL1 c hcL)
  -- the data of `τ̂` and `S`
  obtain ⟨t1, t2, t3, hch, hwin, hA⟩ := hT c hcT
  obtain ⟨hy1, hy2, hyτ, d1, d2, d3⟩ := hA a ha haN
  set y := chiTildeOf D P c a with hy
  obtain ⟨hs1pos, -, hs1u, hs2, hs3⟩ := hSs c hcS t1 t2 t3 hwin a ha hac
  obtain ⟨-, -, hSge, -, -⟩ := hR c hcR a ha hac
  have hyξ : xiStar < y := by
    have : 0 < Kw / c := by positivity
    linarith
  have hyr : epsA c a ≤ Kr * (y - xiStar) := hrl c hcr a y ha hyξ hy2 (by rw [hyτ]; exact hSge)
  have hyr' : Km⁻¹ * epsA c a ≤ y - xiStar := by
    rw [inv_mul_le_iff₀ hKm0]
    have : Kr * (y - xiStar) ≤ Km * (y - xiStar) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    linarith
  obtain ⟨hlt, hrlo, -, hr1, -, hx1pos, hx1lo, -, -, -⟩ := hsz c hcx a ha hac
  obtain ⟨-, -, hcr1⟩ := hq c hcq a (by linarith)
  have hXw : xiStar + Kw / c < chiShOf D.toOuterStripDatum P c a := by
    have : Kw / c < chiShOf D.toOuterStripDatum P c a - xiStar := by
      rw [div_lt_iff₀ hc0]; linarith
    linarith
  have hXr : Km⁻¹ * epsA c a ≤ chiShOf D.toOuterStripDatum P c a - xiStar :=
    le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (le_max_left _ _)) hε0.le) hrlo
  -- the weight `w = 1/t_1(y)`
  have hty := (hwin y hy1 hy2).1
  have hne : t1 y ≠ 0 := by linarith
  have hw : (t1 y)⁻¹ * t1 y = 1 := inv_mul_cancel₀ hne
  have hw0 : 0 < (t1 y)⁻¹ := inv_pos.mpr (by linarith)
  have hw2 : (t1 y)⁻¹ ≤ 2 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hty
    norm_num at this
    exact this
  -- weighted bounds on `t_2, t_3` at `y`
  obtain ⟨b2, b3⟩ := t23_bound hc0 hε0 hε1 hKm hcε hB0 hyr' (hwin y hy1 hy2).2.2.1 (hwin y hy1 hy2).2.2.2
  have ht2 : |t2 y| * epsA c a ≤ Bt := b2.trans hBt2
  have ht3 : |t3 y| * epsA c a ^ 2 ≤ Bt := b3.trans hBt3
  -- `Δ`
  set Δ : ℝ := a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) with hΔ
  have hΔ0 : 0 ≤ Δ := by positivity
  have hED := eps_Delta (c := c) ha0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [d1]; exact (mul_pos hw0 hs1pos).le
  · -- first clause
    have hX : deriv (chiShOf D.toOuterStripDatum P c) a = xj1Of D.toOuterStripDatum P c a := (hj c hcj a (by linarith)).1.deriv
    rw [hX, d1]
    have hT1 : HasDerivAt (tauHatOf D P c) (t1 (chiShOf D.toOuterStripDatum P c a)) (chiShOf D.toOuterStripDatum P c a) := (hch _ hlt).1
    -- the error `e`
    have hee := he c hce t1 a ha hac hT1
    have hee' : |sj1Of D P c t1 a - rj1Of D.toOuterStripDatum P c t1 a| * a ≤ Ce * (epsA c a * Δ) := by rw [hED]; exact hee
    have hep : |sj1Of D P c t1 a - rj1Of D.toOuterStripDatum P c t1 a| / xj1Of D.toOuterStripDatum P c a ≤ K * Ce * Δ := by
      rw [div_le_iff₀ hx1pos]
      have h1 : epsA c a ≤ K * (a * xj1Of D.toOuterStripDatum P c a) := by
        have := hx1lo
        rwa [inv_mul_le_iff₀ (by linarith)] at this
      have h2 : Ce * (epsA c a * Δ) ≤ (K * Ce * Δ * xj1Of D.toOuterStripDatum P c a) * a := by
        have : Ce * (epsA c a * Δ) ≤ Ce * ((K * (a * xj1Of D.toOuterStripDatum P c a)) * Δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hΔ0) hCe.le
        nlinarith only [this]
      exact le_of_mul_le_mul_right (hee'.trans h2) ha0
    -- the difference of the slopes
    have hlip := t1_lip (c := c) (ε := epsA c a) (K := Km) (B := B) (Kw := Kw) (τ := tauHatOf D P c) hc0 hε0 hε1 hKm hcε
      hB0 hch (fun x h1 h2 => ⟨(hwin x h1 h2).2.2.1, (hwin x h1 h2).2.2.2⟩) (by linarith) hXw (by linarith) hXr
      hy1 hy2 hyr'
    have hzz := hz c hcz a ha haN
    have hzz' : |y - chiShOf D.toOuterStripDatum P c a| ≤ Cz * (epsA c a * Δ) := by
      rw [hED]
      have : Cz * lam c * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) =
          Cz * (lam c * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) := by ring
      rw [← this]; exact hzz
    have hdiff : |t1 (chiShOf D.toOuterStripDatum P c a) - t1 y| ≤ Bt * Cz * Δ := by
      have h1 : |t1 (chiShOf D.toOuterStripDatum P c a) - t1 y| * epsA c a ≤ B * (1 + Km ^ 2) * |chiShOf D.toOuterStripDatum P c a - y| := hlip
      rw [abs_sub_comm (chiShOf D.toOuterStripDatum P c a) y] at h1
      have h2 : B * (1 + Km ^ 2) * |y - chiShOf D.toOuterStripDatum P c a| ≤ Bt * (Cz * (epsA c a * Δ)) :=
        mul_le_mul hBt2 hzz' (abs_nonneg _) hBt0
      have h3 : |t1 (chiShOf D.toOuterStripDatum P c a) - t1 y| * epsA c a ≤ (Bt * Cz * Δ) * epsA c a := by
        exact h1.trans (h2.trans (le_of_eq (by ring)))
      exact le_of_mul_le_mul_right h3 hε0
    have hs : sj1Of D P c t1 a = t1 (chiShOf D.toOuterStripDatum P c a) * xj1Of D.toOuterStripDatum P c a + (sj1Of D P c t1 a - rj1Of D.toOuterStripDatum P c t1 a) := by
      unfold rj1Of; ring
    have := alg_D1 hw hw0 hw2 hx1pos hs
    have h5 : 2 * |t1 (chiShOf D.toOuterStripDatum P c a) - t1 y| + 2 * (|sj1Of D P c t1 a - rj1Of D.toOuterStripDatum P c t1 a| / xj1Of D.toOuterStripDatum P c a) ≤ C1 * Δ := by
      rw [hC1]; nlinarith only [hdiff, hep]
    have h6 : C1 * Δ ≤ (C1 + C2 + C3 + 1) * Δ := by nlinarith only [hC20, hC30, hΔ0]
    exact this.trans (h5.trans h6)
  · -- second clause
    rw [d1, d2]
    have := alg_D2 (w := (t1 y)⁻¹) (τ2 := t2 y) hw0 hw2 ha0 hs1pos hε0 hCc.le hBt0 ht2 hs1u hs2
    have h7 : (4 * Bt * Cc + Cc) * ((t1 y)⁻¹ * sj1Of D P c t1 a) / a ≤
        (C1 + C2 + C3 + 1) * ((t1 y)⁻¹ * sj1Of D P c t1 a) / a := by
      apply div_le_div_of_nonneg_right _ ha0.le
      exact mul_le_mul_of_nonneg_right (by linarith only [hC10, hC30]) (mul_pos hw0 hs1pos).le
    exact this.trans h7
  · -- third clause
    rw [d1, d3]
    have := alg_D3 (w := (t1 y)⁻¹) (τ2 := t2 y) (τ3 := t3 y) hw0 hw2 ha0 hs1pos hε0 hCc.le hBt0 ht2 ht3 hs1u hs2 hs3
    have h7 : (Cc ^ 2 * (8 * Bt + 48 * Bt ^ 2) + 12 * Cc ^ 2 * Bt + Cc) * ((t1 y)⁻¹ * sj1Of D P c t1 a) / a ^ 2 ≤
        (C1 + C2 + C3 + 1) * ((t1 y)⁻¹ * sj1Of D P c t1 a) / a ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith only [hC10, hC20]) (mul_pos hw0 hs1pos).le
    exact this.trans h7

/-- **Taper derivative clauses** (`E1`, ninth conjunct, orders `1, 2, 3`), Virasoro instance of `taper_derivOf`.
Class: proved. -/
theorem taper_deriv : E1TaperDeriv := by
  intro P hν
  obtain ⟨C, hC, c1, hc1, h⟩ := taper_derivOf virasoroOuterTipDatum P hν
  refine ⟨C, hC, max c1 1, hc1.trans (le_max_left _ _), fun c hc a ha haN => ?_⟩
  have hc0 : 0 < c := by have := (le_max_right c1 1).trans hc; linarith
  have hev : chiTildeOf virasoroOuterTipDatum P c =ᶠ[𝓝 a] chiTilde P c := by
    filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < a by linarith)] with y hy
    exact chiTildeOf_virasoro P c y (chiSh_spec_half P hc0 (le_of_lt hy)).1.le
  have hd1 : deriv (chiTilde P c) a = deriv (chiTildeOf virasoroOuterTipDatum P c) a := hev.deriv_eq.symm
  have hd2 : deriv (deriv (chiTilde P c)) a = deriv (deriv (chiTildeOf virasoroOuterTipDatum P c)) a :=
    hev.deriv.deriv_eq.symm
  have hd3 : deriv (deriv (deriv (chiTilde P c))) a = deriv (deriv (deriv (chiTildeOf virasoroOuterTipDatum P c))) a :=
    hev.deriv.deriv.deriv_eq.symm
  rw [hd1, hd2, hd3]
  exact h c ((le_max_left _ _).trans hc) a ha haN

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.taper_derivOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms taper_derivOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.taper_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms taper_deriv

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
