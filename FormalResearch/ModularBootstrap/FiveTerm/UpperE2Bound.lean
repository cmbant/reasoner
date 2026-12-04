module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Det
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Pot
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Tip

/-!
# FIVE-U package E2, part 10: the zeroth-order bound `‖Φ̃‖ ≤ C λ`

For the comb logarithm `L = combLog` of `BD`, `Φ̃ = L - c Φ_0 - ΔΦ_δ - (iπ - (3/2) φ_{ξ_*})` splits as
`(φ_{χ'_1} - φ_{χ^sh_1}) + ∑_k (pair_k - 2 φ_{χ̃_k}) + 2 ∑_k (φ_{χ̃_k} - φ_{χ^sh_k}) + R_EM - R_tip`
(`R_EM` the trapezoid remainder `em_sites`, `R_tip` the tip integral `tip_bound`), each of size `O(λ)`.  Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.Upper.Design

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE2
open UpperDesign OuterStrip UpperE1

/-- `‖φ_y(b) - φ_x(b)‖ ≤ C |y - x|` for `x, y ≥ 0`, `b` in the mid band. -/
lemma phi_dist_le : ∃ C : ℝ, 0 < C ∧ ∀ {x y : ℝ} {b : ℂ}, 0 ≤ x → 0 ≤ y → b ∈ combNMid →
    ‖phiZeta (y : ℂ) b - phiZeta (x : ℂ) b‖ ≤ C * |y - x| := by
  obtain ⟨C, hC, h⟩ := combPhiDeriv_sub_le
  refine ⟨C, hC, fun {x y b} hx hy hb => ?_⟩
  rcases le_total x y with hxy | hxy
  · have := h 0 (by norm_num) hx hxy hb
    rw [combPhiDeriv_zero, combPhiDeriv_zero] at this
    rwa [abs_of_nonneg (by linarith)]
  · have := h 0 (by norm_num) hy hxy hb
    rw [combPhiDeriv_zero, combPhiDeriv_zero] at this
    rwa [norm_sub_rev, abs_of_nonpos (by linarith), neg_sub]

/-- The pair detuning bound `‖φ_{χ+iε} + φ_{χ-iε} - 2 φ_χ‖ ≤ C ε² e^{-π|χ - |Re b||}`. -/
lemma pair_detune_le : ∃ C : ℝ, 0 < C ∧ ∀ {χ ε : ℝ} {b : ℂ}, 0 ≤ χ → |ε| ≤ 1 / 8 → b ∈ combNMid →
    ‖phiZeta ((χ : ℂ) + (ε : ℂ) * Complex.I) b + phiZeta ((χ : ℂ) - (ε : ℂ) * Complex.I) b -
        2 * phiZeta (χ : ℂ) b‖ ≤ C * (ε ^ 2 * gX |b.re| χ) := by
  obtain ⟨C, hC, h⟩ := combPhiDeriv_detune_bound
  refine ⟨C, hC, fun {χ ε b} hχ hε hb => ?_⟩
  have := h 0 (by norm_num) hχ hε hb
  simp only [combPhiDeriv_zero] at this
  refine this.trans (le_of_eq ?_)
  unfold gX
  rw [neg_mul]; ring

/-- A nonnegative sequence vanishing for `k > 2N` (`k = j + 2`) is summable, with the finite sum over `Icc 2 (2N)`. -/
lemma hasSum_finite_support (g : ℕ → ℝ) (N : ℕ) (hz : ∀ j : ℕ, 2 * N < j + 2 → g j = 0) :
    HasSum g (∑ k ∈ Finset.Icc 2 (2 * N), g (k - 2)) := by
  have h : HasSum g (∑ j ∈ (Finset.Icc 2 (2 * N)).image (fun k => k - 2), g j) := hasSum_sum_of_ne_finset_zero (by
    intro j hj
    apply hz
    by_contra hcon
    apply hj
    rw [Finset.mem_image]
    exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
  rwa [Finset.sum_image (fun a ha b hb hab => by
    have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)] at h

lemma chiTildeOf_nonneg' (D : OuterTipDatum) (P : CutoffParams) (c a : ℝ) : 0 ≤ chiTildeOf D P c a := by
  have hInf (f : ℝ → Prop) : 0 ≤ sInf {x : ℝ | xiStar ≤ x ∧ f x} := by
    apply Real.sInf_nonneg
    exact fun _ hx => xiStar_pos.le.trans hx.1
  unfold chiTildeOf
  split
  · exact hInf _
  · exact hInf _

lemma chiTilde_nonneg' (P : CutoffParams) (c a : ℝ) : 0 ≤ chiTilde P c a := by
  have hInf (f : ℝ → Prop) : 0 ≤ sInf {x : ℝ | xiStar ≤ x ∧ f x} := by
    apply Real.sInf_nonneg
    exact fun _ hx => xiStar_pos.le.trans hx.1
  unfold chiTilde
  split
  · exact hInf _
  · exact hInf _

lemma chiTildeOf_eq_chiShOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {k : ℕ} (hk : 2 * Nsplit P c < k) :
    chiTildeOf D P c (k : ℝ) = chiShOf D.toOuterStripDatum P c (k : ℝ) := by
  have h : ¬ ((k : ℝ) ≤ 2 * (Nsplit P c : ℝ)) := by
    push Not
    exact_mod_cast hk
  unfold chiTildeOf
  simp only [h, ↓reduceIte]

lemma chiTilde_eq_chiSh (P : CutoffParams) (c : ℝ) {k : ℕ} (hk : 2 * Nsplit P c < k) :
    chiTilde P c (k : ℝ) = chiSh P c (k : ℝ) := by
  have h : ¬ ((k : ℝ) ≤ 2 * (Nsplit P c : ℝ)) := by
    push Not
    exact_mod_cast hk
  unfold chiTilde
  simp only [h, ↓reduceIte]

lemma epsPrimeOf_eq (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) :
    epsPrimeOf D P c k = etaOf D P c k * xj1Of D.toOuterStripDatum P.toCutoffParams c k := by
  unfold epsPrimeOf xj1Of
  rw [div_eq_mul_inv]

lemma epsPrime_eq (P : UpperParams) (c : ℝ) (k : ℕ) :
    epsPrime P c k = eta P c k * xj1 P.toCutoffParams c k := by
  unfold epsPrime xj1
  rw [div_eq_mul_inv]

lemma two_Nsplit_le (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) {c : ℝ} (hc : 20 / kTip ≤ c) :
    (2 * (Nsplit P c : ℝ)) ≤ kTip / 4 * c - 1 := by
  have hk := kTip_pos
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have h1 : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by have := P.ν0_pos; positivity)
  have h2 : 20 ≤ kTip * c := by
    have := (div_le_iff₀ hk).mp hc
    linarith
  have h3 : P.ν0 * c ≤ kTip / 10 * c := mul_le_mul_of_nonneg_right hν hc0.le
  linarith only [h1, h2, h3]

/-- **The zeroth-order bound** over `D : UpperDatum` (`cts:upper-design`, `ctu:tip-window`):
for the comb logarithm with the design sites, `‖Φ̃(b)‖ ≤ (A_1 + A_2 C_e) λ` on `|Im b - 1/2| ≤ 3/32`,
where `C_e` is the constant of the `E1Of D` data used (the site-shift sum, the pair widths). -/
theorem phit_zerothOf (D : UpperDatum) (P0 : CutoffParams) : ∃ A1 A2 : ℝ, 0 ≤ A1 ∧ 0 ≤ A2 ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ Ce : ℝ, 0 ≤ Ce → ∀ P : UpperParams, P.toCutoffParams = P0 → P0.ν0 ≤ kTip / 10 →
    ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ,
    |chi1Of D.toOuterTipDatum P0 c d - chiShOf D.toOuterStripDatum P0 c 1| +
      ∑ k ∈ Finset.Icc 2 (2 * Nsplit P0 c),
        |chiTildeOf D.toOuterTipDatum P0 c (k : ℝ) - chiShOf D.toOuterStripDatum P0 c (k : ℝ)| ≤ Ce * lam c →
    xiStar < chi1Of D.toOuterTipDatum P0 c d →
    (∀ k : ℕ, 2 ≤ k → etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8 ∧
      epsPrimeOf D P c k ≤ Ce * lam c) →
    Summable (fun j : ℕ => Real.exp (-(π * chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ)))) →
    ∀ b : ℂ, |b.im - 1 / 2| ≤ 3 / 32 →
      ‖combLog (chi1Of D.toOuterTipDatum P0 c d)
          (fun j => chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ))
          (fun j => epsPrimeOf D P c (j + 2)) b
          - (c : ℂ) * Phi0 b - D.toOuterStripDatum.DeltaPhi (delta P0 c) b
          - ((π : ℂ) * Complex.I - (3 / 2 : ℂ) * phiY xiStar b)‖
        ≤ (A1 + A2 * Ce) * lam c := by
  let DS := D.toOuterStripDatum
  let DT := D.toOuterTipDatum
  obtain ⟨Cφ, hCφ, hdist⟩ := phi_dist_le
  obtain ⟨Cd, hCd, hpair⟩ := pair_detune_le
  obtain ⟨Cem, hCem, c1e, hc1e, hem⟩ := em_sitesOf DS P0
  obtain ⟨Ct, hCt, c1t, hc1t, htip⟩ := tip_boundOf DS P0
  obtain ⟨K, M, hK, hM, c1d, hc1d, hdet⟩ := detune_sum_leOf DS P0
  obtain ⟨c1i, hc1i, hint⟩ := integral_F_eqOf DS P0
  obtain ⟨c1c, hc1c, hcal⟩ := chiShOf_calculus DS P0
  obtain ⟨Cs, hCs, hCsb⟩ := norm_phiZeta_le'
  have hk := kTip_pos
  have hKd := P0.Kδ_pos
  have hK0 : 0 ≤ K := by linarith
  refine ⟨Cd * Real.exp 1 * M ^ 2 + Cem + Ct, 3 * Cφ + 3 / 8 * Cd * K, by positivity, by positivity,
    max (max (max c1e c1t) (max c1d c1i)) (max (max c1c ((16 * P0.Kδ) ^ 2 + 1)) (20 / kTip)), ?_, ?_⟩
  · exact hc1e.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  intro Ce hCe P hP hν c hc d hchi hxi hw hsum b hb
  subst hP
  have hce : c1e ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hct : c1t ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hcd : c1d ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hc)
  have hci : c1i ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hc)
  have hcc : c1c ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hc)
  have hc4 : (16 * P.Kδ) ^ 2 + 1 ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hc)
  have hc20 : 20 / kTip ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  set P0 : CutoffParams := P.toCutoffParams with hP0
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P0.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P0 hc1'
  have hδ1 := delta_lt_quarter P0 hc4
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hb' : |b.im - 1 / 2| < 1 / 8 := lt_of_le_of_lt hb (by norm_num)
  have hbM : b ∈ combNMid := by
    change |b.im - 1 / 2| < 17 / 64
    linarith
  have hbN : b ∈ combN := by
    change |b.im - 1 / 2| ≤ 1 / 4
    linarith
  have hN2 := two_Nsplit_le P0 hν hc20
  obtain ⟨hj, hpos⟩ := hcal c hcc
  -- the pair widths and sites
  have hε : ∀ k : ℕ, 2 ≤ k → 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ Ce * lam c ∧
      epsPrimeOf D P c k ≤ xj1Of DS P0 c k / 4 ∧ epsPrimeOf D P c k ≤ 1 / 8 := by
    intro k hk2
    obtain ⟨h1, h2, h3, h4⟩ := hw k hk2
    refine ⟨h2, h4, ?_, h3⟩
    rw [epsPrimeOf_eq]
    have hx : 0 < xj1Of DS P0 c k := hpos k (by exact_mod_cast (by omega : 1 ≤ k))
    nlinarith only [h1, hx]
  have hs : ∀ k : ℕ, 2 * Nsplit P0 c < k → chiTildeOf DT P0 c (k : ℝ) = chiShOf DS P0 c (k : ℝ) :=
    fun k hk => chiTildeOf_eq_chiShOf DT P0 c hk
  obtain ⟨hWs, hWb⟩ := hdet Ce hCe c hcd (fun k => epsPrimeOf D P c k) (fun k : ℕ => chiTildeOf DT P0 c (k : ℝ))
    |b.re| (Nsplit P0 c) hN2 hε hs hsum
  -- sequences
  set sq : ℕ → ℝ := fun j => chiTildeOf DT P0 c ((j + 2 : ℕ) : ℝ) with hsq
  set eq' : ℕ → ℝ := fun j => epsPrimeOf D P c (j + 2) with heq'
  have hs0 : ∀ j, 0 ≤ sq j := fun j => chiTildeOf_nonneg' DT P0 c _
  have he : ∀ j, |eq' j| ≤ 1 / 8 := fun j => by
    obtain ⟨h1, -, -, h4⟩ := hε (j + 2) (by omega)
    rw [abs_of_nonneg h1]; exact h4
  have ht0 : ∀ j : ℕ, 0 < chiShOf DS P0 c ((j + 2 : ℕ) : ℝ) := fun j => by
    obtain ⟨hlt, -, -⟩ := chiShOf_spec DS P0 hc0 (show (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      push_cast; linarith)
    exact xiStar_pos.trans hlt
  set pj : ℕ → ℂ := fun j => phiZeta ((sq j : ℂ) + (eq' j : ℂ) * Complex.I) b +
    phiZeta ((sq j : ℂ) - (eq' j : ℂ) * Complex.I) b with hpj
  set uj : ℕ → ℂ := fun j => phiZeta (sq j : ℂ) b with huj
  set vj : ℕ → ℂ := fun j => phiZeta (chiShOf DS P0 c ((j + 2 : ℕ) : ℝ) : ℂ) b with hvj
  have hp : Summable pj := summable_pairTerm (s := sq) (e := eq') hs0 he hsum hbN
  have hv : Summable vj := by
    obtain ⟨hFs, -, -⟩ := hem c hce b hb'
    have h1 := (summable_nat_add_iff 1).mpr hFs
    have h2 := h1.mul_left (1 / 2 : ℂ)
    refine h2.congr (fun n => ?_)
    simp only [hvj]
    have : (1 : ℝ) + ((n + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [this]; ring
  -- the detuning and site-move sums
  have hg2 : HasSum (fun j : ℕ => |chiTildeOf DT P0 c ((j + 2 : ℕ) : ℝ) - chiShOf DS P0 c ((j + 2 : ℕ) : ℝ)|)
      (∑ k ∈ Finset.Icc 2 (2 * Nsplit P0 c), |chiTildeOf DT P0 c (k : ℝ) - chiShOf DS P0 c (k : ℝ)|) := by
    have := hasSum_finite_support
      (fun j : ℕ => |chiTildeOf DT P0 c ((j + 2 : ℕ) : ℝ) - chiShOf DS P0 c ((j + 2 : ℕ) : ℝ)|) (Nsplit P0 c)
      (fun j hj => by rw [chiTildeOf_eq_chiShOf DT P0 c (k := j + 2) hj, sub_self, abs_zero])
    convert this using 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have h2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    simp only [Nat.sub_add_cancel h2]
  have hWb' : ∑' j : ℕ, eq' j ^ 2 * gX |b.re| (sq j) ≤ (3 / 8 * K * Ce + Real.exp 1 * M ^ 2) * lam c := hWb
  have hWs' : Summable (fun j : ℕ => eq' j ^ 2 * gX |b.re| (sq j)) := hWs
  have hg : HasSum (fun j : ℕ => Cd * (eq' j ^ 2 * gX |b.re| (sq j)) +
      2 * Cφ * |chiTildeOf DT P0 c ((j + 2 : ℕ) : ℝ) - chiShOf DS P0 c ((j + 2 : ℕ) : ℝ)|)
      (Cd * ∑' j : ℕ, eq' j ^ 2 * gX |b.re| (sq j) +
        2 * Cφ * ∑ k ∈ Finset.Icc 2 (2 * Nsplit P0 c),
          |chiTildeOf DT P0 c (k : ℝ) - chiShOf DS P0 c (k : ℝ)|) :=
    (hWs'.hasSum.mul_left Cd).add (hg2.mul_left (2 * Cφ))
  have hpt : ∀ j : ℕ, ‖pj j - 2 * vj j‖ ≤ Cd * (eq' j ^ 2 * gX |b.re| (sq j)) +
      2 * Cφ * |chiTildeOf DT P0 c ((j + 2 : ℕ) : ℝ) - chiShOf DS P0 c ((j + 2 : ℕ) : ℝ)| := by
    intro j
    have h1 : ‖pj j - 2 * uj j‖ ≤ Cd * (eq' j ^ 2 * gX |b.re| (sq j)) := hpair (hs0 j) (he j) hbM
    have h2 : ‖uj j - vj j‖ ≤ Cφ * |chiTildeOf DT P0 c ((j + 2 : ℕ) : ℝ) - chiShOf DS P0 c ((j + 2 : ℕ) : ℝ)| :=
      hdist (ht0 j).le (hs0 j) hbM
    have h3 : pj j - 2 * vj j = (pj j - 2 * uj j) + 2 * (uj j - vj j) := by ring
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    linarith only [h1, h2]
  have hX2 : ‖(∑' j, pj j) - 2 * ∑' j, vj j‖ ≤ Cd * ((3 / 8 * K * Ce + Real.exp 1 * M ^ 2) * lam c) +
      2 * Cφ * (Ce * lam c) := by
    have heq : (∑' j, pj j) - 2 * ∑' j, vj j = ∑' j, (pj j - 2 * vj j) := by
      rw [hp.tsum_sub (hv.mul_left 2), tsum_mul_left]
    rw [heq]
    refine (tsum_of_norm_bounded hg hpt).trans ?_
    have hS2 : ∑ k ∈ Finset.Icc 2 (2 * Nsplit P0 c),
        |chiTildeOf DT P0 c (k : ℝ) - chiShOf DS P0 c (k : ℝ)| ≤ Ce * lam c := by
      have := abs_nonneg (chi1Of DT P0 c d - chiShOf DS P0 c 1)
      linarith only [hchi, this]
    have := mul_le_mul_of_nonneg_left hWb' hCd.le
    have := mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ 2 * Cφ)
    linarith only [this, ‹Cd * _ ≤ _›]
  -- Euler--Maclaurin, change of variables, potential and tip
  obtain ⟨hFs, hFi, hRem⟩ := hem c hce b hb'
  obtain ⟨hFi', hFeq⟩ := hint c hci b hb'
  obtain ⟨hlt1, -, -⟩ := chiShOf_spec DS P0 hc0 (le_refl (1 : ℝ))
  have hpot := potential_eq_integralOf DS P0 c hδ0 hδ1 hb'
  have hGint := integrableOn_two_deriv_McOf_phi DS P0 c hδ0 hδ1 hb'
  have hsplitI : ∫ y in Ioi xiStar, ((2 * deriv (McOf DS P0 c) y : ℝ) : ℂ) * phiZeta (y : ℂ) b =
      (∫ y in Ioc xiStar (chiShOf DS P0 c 1), ((2 * deriv (McOf DS P0 c) y : ℝ) : ℂ) * phiZeta (y : ℂ) b) +
        ∫ y in Ioi (chiShOf DS P0 c 1), ((2 * deriv (McOf DS P0 c) y : ℝ) : ℂ) * phiZeta (y : ℂ) b := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hGint.mono_set Ioc_subset_Ioi_self) (hGint.mono_set (Ioi_subset_Ioi hlt1.le)),
      Ioc_union_Ioi_eq_Ioi hlt1.le]
  have hT := htip c hct b hb
  have hF0 : (∑' n : ℕ, (2 : ℂ) * phiZeta (chiShOf DS P0 c (1 + n) : ℂ) b) =
      2 * phiZeta (chiShOf DS P0 c 1 : ℂ) b + 2 * ∑' j, vj j := by
    rw [hFs.tsum_eq_zero_add]
    congr 1
    · simp
    · rw [← tsum_mul_left]
      refine tsum_congr (fun n => ?_)
      simp only [hvj]
      have : (1 : ℝ) + ((n + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [this]
  have hid : combLog (chi1Of DT P0 c d) sq eq' b - (c : ℂ) * Phi0 b - DS.DeltaPhi (delta P0 c) b -
        ((π : ℂ) * Complex.I - (3 / 2 : ℂ) * phiY xiStar b) =
      (phiZeta (chi1Of DT P0 c d : ℂ) b - phiZeta (chiShOf DS P0 c 1 : ℂ) b) +
      ((∑' j, pj j) - 2 * ∑' j, vj j) +
      ((∑' n : ℕ, (2 : ℂ) * phiZeta (chiShOf DS P0 c (1 + n) : ℂ) b) -
          (∫ a in Ioi (1 : ℝ), (2 : ℂ) * phiZeta (chiShOf DS P0 c a : ℂ) b) -
          (2 : ℂ) * phiZeta (chiShOf DS P0 c 1 : ℂ) b / 2) -
      ((∫ y in Ioc xiStar (chiShOf DS P0 c 1), ((2 * deriv (McOf DS P0 c) y : ℝ) : ℂ) * phiZeta (y : ℂ) b) -
        (3 / 2 : ℂ) * phiZeta (xiStar : ℂ) b) := by
    rw [phiY_eq_phiZeta xiStar_pos hb']
    have hL : combLog (chi1Of DT P0 c d) sq eq' b =
        (π : ℂ) * Complex.I + phiZeta (chi1Of DT P0 c d : ℂ) b + ∑' j, pj j := rfl
    rw [hL]
    linear_combination (-1 : ℂ) * hF0 + hFeq - hsplitI + hpot
  have hX1 : ‖phiZeta (chi1Of DT P0 c d : ℂ) b - phiZeta (chiShOf DS P0 c 1 : ℂ) b‖ ≤ Cφ * (Ce * lam c) := by
    have h1 := hdist (xiStar_pos.le.trans hlt1.le) (xiStar_pos.le.trans hxi.le) hbM
    have h2 : |chi1Of DT P0 c d - chiShOf DS P0 c 1| ≤ Ce * lam c := by
      have : 0 ≤ ∑ k ∈ Finset.Icc 2 (2 * Nsplit P0 c),
          |chiTildeOf DT P0 c (k : ℝ) - chiShOf DS P0 c (k : ℝ)| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith only [hchi, this]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hCφ.le)
  have hfin : ‖combLog (chi1Of DT P0 c d) sq eq' b - (c : ℂ) * Phi0 b - DS.DeltaPhi (delta P0 c) b -
        ((π : ℂ) * Complex.I - (3 / 2 : ℂ) * phiY xiStar b)‖ ≤
      Cφ * (Ce * lam c) + (Cd * ((3 / 8 * K * Ce + Real.exp 1 * M ^ 2) * lam c) + 2 * Cφ * (Ce * lam c)) +
        Cem * lam c + Ct * lam c := by
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_add₃_le).trans ?_) hT
    linarith only [hX1, hX2, hRem]
  refine hfin.trans (le_of_eq ?_)
  ring

/-- **The zeroth-order bound**: for the comb logarithm with the design sites, `‖Φ̃(b)‖ ≤ (A_1 + A_2 C_e) λ` on
`|Im b - 1/2| ≤ 3/32`, where `C_e` is the constant of the `E1` data used (the site-shift sum, the pair widths). -/
theorem phit_zeroth (P0 : CutoffParams) : ∃ A1 A2 : ℝ, 0 ≤ A1 ∧ 0 ≤ A2 ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ Ce : ℝ, 0 ≤ Ce → ∀ P : UpperParams, P.toCutoffParams = P0 → P0.ν0 ≤ kTip / 10 →
    ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ,
    |chi1 P0 c d - chiSh P0 c 1| + ∑ k ∈ Finset.Icc 2 (2 * Nsplit P0 c),
        |chiTilde P0 c (k : ℝ) - chiSh P0 c (k : ℝ)| ≤ Ce * lam c →
    xiStar < chi1 P0 c d →
    (∀ k : ℕ, 2 ≤ k → eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8 ∧
      epsPrime P c k ≤ Ce * lam c) →
    Summable (fun j : ℕ => Real.exp (-(π * chiTilde P0 c ((j + 2 : ℕ) : ℝ)))) →
    ∀ b : ℂ, |b.im - 1 / 2| ≤ 3 / 32 →
      ‖combLog (chi1 P0 c d) (fun j => chiTilde P0 c ((j + 2 : ℕ) : ℝ)) (fun j => epsPrime P c (j + 2)) b
          - (c : ℂ) * Phi0 b - DeltaPhi (delta P0 c) b - ((π : ℂ) * Complex.I - (3 / 2 : ℂ) * phiY xiStar b)‖
        ≤ (A1 + A2 * Ce) * lam c := by
  by_cases hν0 : P0.ν0 ≤ kTip / 10
  · obtain ⟨A1, A2, hA1, hA2, c1, hc1, hph⟩ := phit_zerothOf virasoroUpperDatum P0
    obtain ⟨c1m, hc1m, hm⟩ := mid_point P0 hν0
    refine ⟨A1, A2, hA1, hA2, max c1 c1m, le_trans hc1 (le_max_left _ _),
      fun Ce hCe P hP hν c hc d hchi hxi hw hsum b hb => ?_⟩
    subst hP
    have hcc1 : c1 ≤ c := (le_max_left _ _).trans hc
    have hccm : c1m ≤ c := (le_max_right _ _).trans hc
    have hcpos : 0 < c := lt_of_lt_of_le one_pos (hc1.trans hcc1)
    have hchi1 : chi1Of virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c d =
        chi1 P.toCutoffParams c d := chi1Of_virasoro P.toCutoffParams c d
    have hchiT : ∀ k : ℕ, 2 ≤ k →
        chiTildeOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c (k : ℝ) =
          chiTilde P.toCutoffParams c (k : ℝ) := fun k hk =>
      chiTildeOf_virasoro P.toCutoffParams c (k : ℝ)
        (chiSh_spec_half P.toCutoffParams hcpos (by
          have : (2 : ℝ) ≤ k := by exact_mod_cast hk
          linarith)).1.le
    have hcoshm1 : ∀ k : ℕ, 2 ≤ k → coshm1Of virasoroUpperDatum P c k = coshm1 P c k := by
      intro k hk2
      by_cases h1 : k ≤ P.n0
      · exact coshm1Of_virasoro_low P c h1
      · by_cases h2 : k ≤ Nsplit P.toCutoffParams c
        · have hk1 : (1 / 2 : ℝ) ≤ (k : ℝ) := by
            have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
            linarith
          exact coshm1Of_virasoro_mid P c (chiSh_spec_half P.toCutoffParams hcpos hk1).1.le
            (hm c hccm k hk2 h2).1.le
        · exact coshm1Of_virasoro_high P c h1 h2
    have heta : ∀ k : ℕ, 2 ≤ k → etaOf virasoroUpperDatum P c k = UpperDesign.eta P c k := fun k hk => by
      unfold etaOf UpperDesign.eta; rw [hcoshm1 k hk]
    have heps : ∀ k : ℕ, 2 ≤ k → epsPrimeOf virasoroUpperDatum P c k = epsPrime P c k := fun k hk => by
      unfold epsPrimeOf epsPrime; rw [heta k hk]; rfl
    have hres := hph Ce hCe P rfl hν c hcc1 d
      (by
        rw [hchi1]
        have hsum_eq : ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
            |chiTildeOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c (k : ℝ) -
              chiShOf virasoroUpperDatum.toOuterStripDatum P.toCutoffParams c (k : ℝ)| =
          ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
            |chiTilde P.toCutoffParams c (k : ℝ) - chiSh P.toCutoffParams c (k : ℝ)| :=
          Finset.sum_congr rfl fun k hk => by rw [hchiT k (Finset.mem_Icc.mp hk).1]; rfl
        rw [hsum_eq]; exact hchi)
      (by rwa [hchi1])
      (fun k hk => by rw [heta k hk, heps k hk]; exact hw k hk)
      (by
        have heq : (fun j : ℕ => Real.exp (-(π * chiTildeOf virasoroUpperDatum.toOuterTipDatum
            P.toCutoffParams c ((j + 2 : ℕ) : ℝ)))) =
          fun j : ℕ => Real.exp (-(π * chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ))) :=
          funext fun j => by rw [hchiT (j + 2) (by omega)]
        rwa [heq])
      b hb
    have hfun1 : (fun j : ℕ => chiTildeOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) =
        fun j : ℕ => chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ) :=
      funext fun j => hchiT (j + 2) (by omega)
    have hfun2 : (fun j : ℕ => epsPrimeOf virasoroUpperDatum P c (j + 2)) =
        fun j : ℕ => epsPrime P c (j + 2) :=
      funext fun j => heps (j + 2) (by omega)
    rw [hchi1, hfun1, hfun2] at hres
    exact hres
  · exact ⟨0, 0, le_rfl, le_rfl, 1, le_rfl, fun _ _ _ _ hν => absurd hν hν0⟩

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
