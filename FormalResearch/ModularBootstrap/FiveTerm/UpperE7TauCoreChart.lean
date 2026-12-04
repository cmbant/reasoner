module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauCoreAiry
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceTau

/-!
# FIVE-U package E7, part 91: `PieceReg` for the Airy comparison `E_{2N}(u(x))` and `TauCoreReg` from the chart identity

`airyCoreE P c d x = (F_{2N} - G_{2N} - R)(u(x))`, `u = -κ σ̂(x)`, `N = N_split` (the Airy lemma `airy_FG_value`).  `pieceReg_airyCore`: it is a
`PieceReg` (rate `1/c`, `C¹` extension across the zeros of `Ai` by `airyEK_c1_ext`).  `TauCoreChart` is the remaining chart bookkeeping
(`pieceTauCore - airyCoreE` is a `PieceReg`: the lattice sites versus `a_k`, `GPair`/`T_red`/`lobeTerm` versus `-R`, `tau_potential_closed`;
TeX `ctu:tip-kernel (1)`, proof Step 3), and `tauCoreReg_of_chart : TauCoreChart → TauCoreReg`.  Class: proved; `TauCoreChart` open.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE6
  FormalResearch.ModularBootstrap.Upper.Comb

/-- The Airy comparison term `(F_{2N} - G_{2N} - R)(u(x))`, `u = -κ σ̂(x)`. -/
noncomputable def airyCoreE (P : UpperParams) (c _d x : ℝ) : ℝ :=
  airyEK (2 * Nsplit P.toCutoffParams c) (-(kappaComb * sigmaHat P.toCutoffParams c x))

lemma two_rpow_ge : (79 / 50 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := by
  by_contra h
  push Not at h
  have h0 : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have h3 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 < (79 / 50 : ℝ) ^ 3 := pow_lt_pow_left₀ h h0 (by norm_num)
  have h4 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h4] at h3
  norm_num at h3

/-- `a_N ≥ -(2/3) s(2N + 1/4)` for `N ≥ N₁`. -/
lemma airyZero_window_ge : ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
    -(2 / 3) * airyCell (((2 * N : ℕ) : ℝ) + 1 / 4) ≤ airyZero N := by
  obtain ⟨Cη, hCη, hη⟩ := airyZero_cell
  obtain ⟨K0, hK0, hK0'⟩ := exists_K0 (Cη := 4 * Cη) (by positivity)
  refine ⟨K0, fun N hN => ?_⟩
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast le_trans hK0 hN
  have h1 := hη N (le_trans hK0 hN)
  have h2 : Cη * (N : ℝ) ^ (-(4 / 3) : ℝ) ≤ Cη := by
    have : (N : ℝ) ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNR (by norm_num)
    nlinarith
  have h3 : airyCell ((N : ℝ) - 1 / 4) ≤ airyKap * (N : ℝ) ^ (2 / 3 : ℝ) :=
    airyCell_mono (by linarith) (by linarith)
  have h4 : airyKap * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ≤ airyCell (((2 * N : ℕ) : ℝ) + 1 / 4) :=
    airyCell_mono (a := 2 * (N : ℝ)) (by positivity) (by push_cast; linarith)
  have h5 : (2 * (N : ℝ)) ^ (2 / 3 : ℝ) = 2 ^ (2 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) :=
    Real.mul_rpow (by norm_num) (by positivity)
  have h6 := hK0' N hN
  have hk := airyKap_pos
  have h7 := two_rpow_ge
  have hNp : 0 < (N : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have h8 : airyKap * (N : ℝ) ^ (2 / 3 : ℝ) * (79 / 50) ≤ airyKap * (N : ℝ) ^ (2 / 3 : ℝ) * 2 ^ (2 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  have h9 := (abs_le.mp h1).2
  unfold airyZeroAbs at h9
  rw [h5] at h4
  nlinarith

/-- `(1/λ) K^{-5/3} ≤ k_tip^{2/3} ν₀^{-5/3} / c` for `K ≥ ν₀ c`. -/
lemma lam_inv_rate {c K nu : ℝ} (hc : 0 < c) (hnu : 0 < nu) (hK : nu * c ≤ K) :
    (lam c)⁻¹ * K ^ (-(5 / 3) : ℝ) ≤ kTip ^ (2 / 3 : ℝ) * nu ^ (-(5 / 3) : ℝ) / c := by
  have hk := kTip_pos
  have h1 : (lam c)⁻¹ = kTip ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) := by
    show ((kTip * c) ^ (-(2 / 3) : ℝ))⁻¹ = _
    rw [← Real.rpow_neg (by positivity), neg_neg, Real.mul_rpow hk.le hc.le]
  have h2 : K ^ (-(5 / 3) : ℝ) ≤ (nu * c) ^ (-(5 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hK (by norm_num)
  rw [Real.mul_rpow hnu.le hc.le] at h2
  have h3 : c ^ (2 / 3 : ℝ) * c ^ (-(5 / 3) : ℝ) = c⁻¹ := by
    rw [← Real.rpow_add hc]; norm_num; exact Real.rpow_neg_one c
  rw [h1]
  calc kTip ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) * K ^ (-(5 / 3) : ℝ)
      ≤ kTip ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) * (nu ^ (-(5 / 3) : ℝ) * c ^ (-(5 / 3) : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = kTip ^ (2 / 3 : ℝ) * nu ^ (-(5 / 3) : ℝ) * (c ^ (2 / 3 : ℝ) * c ^ (-(5 / 3) : ℝ)) := by ring
    _ = _ := by rw [h3]; ring

/-- **`PieceReg` for the Airy comparison term** on a window with `WindowGeo`. -/
theorem pieceReg_airyCore_of_geo (P : UpperParams) (Ce Cs : ℝ) (r B c1g : ℝ) (hB : 0 < B) (hc1g : 1 ≤ c1g)
    (hgeo : WindowGeo P r B c1g) : ∀ ρ₂ : ℝ, ρ₂ ≤ r → PieceReg ρ₂ P Ce Cs (airyCoreE P) := by
  intro ρ₂ hρ₂
  obtain ⟨CA, hCA, K0, hK0, hAiry⟩ := airy_FG_value
  obtain ⟨Cη, hCη, hη⟩ := airyZero_cell
  obtain ⟨K1, hK1, hK1'⟩ := exists_K0 hCη
  obtain ⟨N1, hN1⟩ := airyZero_window_ge
  have hν0 := P.toCutoffParams.ν0_pos
  have hk := kTip_pos
  have hκ := kappaComb_pos
  set ν := P.toCutoffParams.ν0 with hνdef
  set Mx : ℝ := max (max (K0 : ℝ) (K1 : ℝ)) (N1 : ℝ) with hMx
  have hMx0 : 0 ≤ Mx := le_trans (Nat.cast_nonneg _) ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨CA / ν + CA * kappaComb * B * (kTip ^ (2 / 3 : ℝ) * ν ^ (-(5 / 3) : ℝ)),
    max (max 1 c1g) (max (2 / ν) (2 * Mx / ν)), by positivity,
    (le_max_left (1 : ℝ) c1g).trans (le_max_left _ _), ?_⟩
  intro c d hc hH hdisp heps hd hd3 lo hlo1 hlo2
  simp only [max_le_iff] at hc
  obtain ⟨⟨hc1, hcg⟩, hcN, hcM⟩ := hc
  have hc0 : 0 < c := by linarith
  obtain ⟨hN2, hgeo'⟩ := hgeo c hcg
  obtain ⟨hmono, hder, hcont, hge⟩ := hgeo' lo (by linarith) hlo2
  set N := Nsplit P.toCutoffParams c with hNdef
  have hNge := nsplit_ge P.toCutoffParams hcN
  set xs := xsplit P.toCutoffParams c with hxs
  have hNM : Mx ≤ (N : ℝ) := by
    have : 2 * Mx / ν ≤ c := hcM
    rw [div_le_iff₀ hν0] at this
    linarith [hNge.2]
  have hK0N : K0 ≤ N := by
    have : (K0 : ℝ) ≤ N := (((le_max_left _ _).trans (le_max_left _ _)).trans hNM : (K0 : ℝ) ≤ N)
    exact_mod_cast this
  have hK1N : K1 ≤ N := by
    have : (K1 : ℝ) ≤ N := (((le_max_right _ _).trans (le_max_left _ _)).trans hNM : (K1 : ℝ) ≤ N)
    exact_mod_cast this
  have hN1N : N1 ≤ N := by
    have : (N1 : ℝ) ≤ N := ((le_max_right _ _).trans hNM : (N1 : ℝ) ≤ N)
    exact_mod_cast this
  set K : ℕ := 2 * N with hKdef
  have hKge : K0 ≤ K := by omega
  have hK1ge : 1 ≤ K := by have := le_trans hK0 hKge; exact this
  have hKcast : (K : ℝ) = 2 * (N : ℝ) := by rw [hKdef]; push_cast; ring
  have hKν : ν * c ≤ (K : ℝ) := by rw [hKcast]; linarith [hNge.2]
  have hKK := hK1' K (by omega)
  obtain ⟨Et, hΩ, hEeq⟩ := airyEK_c1_ext hCη hη hK1ge hKK
  set S := airyCell ((K : ℝ) + 1 / 4) with hS
  have hKS : airyKap * (K : ℝ) ^ (2 / 3 : ℝ) ≤ S :=
    airyCell_mono (a := (K : ℝ)) (by positivity) (by linarith)
  have hS0 : 0 < S := lt_of_lt_of_le (by have := airyKap_pos; have : (0 : ℝ) < K := by linarith [hKν, mul_pos hν0 hc0]
                                         positivity) hKS
  set u : ℝ → ℝ := fun x => -(kappaComb * sigmaHat P.toCutoffParams c x) with hu
  have hwin : ∀ x ∈ Icc lo xs, -(2 / 3) * S ≤ u x := by
    intro x hx
    have h1 := hge x hx
    have h2 := hN1 N hN1N
    have : (((2 * N : ℕ) : ℝ) + 1 / 4) = (K : ℝ) + 1 / 4 := by rw [hKdef]
    rw [this] at h2
    exact h2.trans h1
  have hu' : ∀ x ∈ Icc lo xs, HasDerivAt u (-(kappaComb * deriv (sigmaHat P.toCutoffParams c) x)) x :=
    fun x hx => (((hder x hx).1).const_mul kappaComb).neg
  have hEtd : ∀ x ∈ Icc lo xs, HasDerivAt Et (deriv Et (u x)) (u x) := fun x hx =>
    ((hΩ (u x) (by linarith [hwin x hx])).differentiableAt (by norm_num)).hasDerivAt
  have hnz : ∀ x ∈ Icc lo xs, ¬ Bad7 P c x → airyAi (u x) ≠ 0 := by
    intro x hx hb h0
    apply hb
    left
    have hle : u x ≤ 0 := by
      by_contra h
      exact (airyAi_pos (not_le.mp h).le).ne' h0
    obtain ⟨n, hn1, hn⟩ := exists_airyZero_eq h0 hle
    exact ⟨n, hn1, hn⟩
  set D : ℝ → ℝ := fun x => deriv Et (u x) * (-(kappaComb * deriv (sigmaHat P.toCutoffParams c) x)) with hD
  have hfin := bad7_window_finite P c lo (by omega) hmono hge
  refine ⟨fun x => Et (u x), D, {x | x ∈ Icc lo xs ∧ Bad7 P c x}, hfin, fun x hx hb => ⟨hx, hb⟩,
    fun x hx => (((hEtd x hx).comp x (hu' x hx))).hasDerivWithinAt, ?_, ?_, ?_⟩
  · intro x hx
    have huc : ContinuousAt u x := (hu' x hx).continuousAt
    have h1 : ContinuousAt (fun y => deriv Et (u y)) x :=
      ContinuousAt.comp (f := u) (continuousAt_deriv_of_c1 (hΩ (u x) (by linarith [hwin x hx]))) huc
    exact (h1.continuousWithinAt.mul (continuousWithinAt_const.mul (hcont x hx)).neg)
  · intro x hx hb
    exact hEeq (u x) (hnz x hx hb)
  · intro x hx hxB
    have hxI : x ∈ Icc lo xs := Ioo_subset_Icc_self hx
    have hb : ¬ Bad7 P c x := fun h => hxB ⟨hxI, h⟩
    have hAi := hnz x hxI hb
    have hwx := hwin x hxI
    obtain ⟨hA1, hA2⟩ := hAiry K hKge (u x) hwx hAi
    have hS' : 0 < u x + airyCell ((K : ℝ) + 1 / 4) := by linarith
    have hdF := (airyEK_hasDerivAt K hS' hAi).comp x (hu' x hxI)
    have hFeq : airyCoreE P c d = fun y => airyEK K (u y) := rfl
    have hdF' : HasDerivAt (fun y => airyEK K (u y)) ((2 * (∑ i ∈ Finset.range K, 1 / (u x + airyZeroAbs (i + 1)) -
        airyAi' (u x) / airyAi (u x) - airyPcl (u x) ((K : ℝ) + 1 / 4) - √(u x))) *
        (-(kappaComb * deriv (sigmaHat P.toCutoffParams c) x))) x := hdF
    rw [hFeq, hdF'.deriv]
    have hFx : |airyEK K (u x)| ≤ CA / ν / c := by
      refine hA1.trans ?_
      have : CA / (K : ℝ) ≤ CA / (ν * c) := div_le_div_of_nonneg_left hCA (by positivity) hKν
      rw [div_div]; exact this
    have hbσ := (hder x hxI).2
    have key : ∀ e σ' : ℝ, |e| ≤ CA * (K : ℝ) ^ (-(5 / 3) : ℝ) → |σ'| ≤ B / lam c →
        |e * (-(kappaComb * σ'))| ≤ CA * kappaComb * B * (kTip ^ (2 / 3 : ℝ) * ν ^ (-(5 / 3) : ℝ)) / c := by
      intro e σ' he hs
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos hκ]
      have h1 : kappaComb * |σ'| ≤ kappaComb * (B / lam c) := mul_le_mul_of_nonneg_left hs hκ.le
      have h2 := lam_inv_rate hc0 hν0 hKν
      have h3 : CA * (K : ℝ) ^ (-(5 / 3) : ℝ) * (kappaComb * (B / lam c)) =
          CA * kappaComb * B * ((lam c)⁻¹ * (K : ℝ) ^ (-(5 / 3) : ℝ)) := by
        rw [div_eq_mul_inv]; ring
      calc _ ≤ (CA * (K : ℝ) ^ (-(5 / 3) : ℝ)) * (kappaComb * (B / lam c)) :=
            mul_le_mul he h1 (by positivity) (by positivity)
        _ = CA * kappaComb * B * ((lam c)⁻¹ * (K : ℝ) ^ (-(5 / 3) : ℝ)) := h3
        _ ≤ CA * kappaComb * B * (kTip ^ (2 / 3 : ℝ) * ν ^ (-(5 / 3) : ℝ) / c) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have hDx := key _ _ hA2 hbσ
    have : (CA / ν + CA * kappaComb * B * (kTip ^ (2 / 3 : ℝ) * ν ^ (-(5 / 3) : ℝ))) / c =
        CA / ν / c + CA * kappaComb * B * (kTip ^ (2 / 3 : ℝ) * ν ^ (-(5 / 3) : ℝ)) / c := by ring
    rw [this]
    have hFx' : |airyEK K (u x)| = |airyCoreE P c d x| := rfl
    show |airyEK K (u x)| + _ ≤ _
    linarith

/-- **`PieceReg` for the Airy comparison term, uniform** (same shape as `pieceReg_tail`). -/
theorem pieceReg_airyCore : ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceReg ρ₂ P Ce Cs (airyCoreE P) := by
  obtain ⟨r, hr0, -, hU⟩ := window_geo_unif
  refine ⟨r, hr0, kTip / 10, by have := kTip_pos; positivity, fun ρ₂ hρ₂ P hP Ce Cs _ => ?_⟩
  obtain ⟨B, c1g, hB, hc1g, hgeo⟩ := hU P hP
  exact pieceReg_airyCore_of_geo P Ce Cs r B c1g hB hc1g hgeo ρ₂ hρ₂

/-- **Named input (chart bookkeeping of `TauCoreReg`)**: `pieceTauCore` equals the Airy comparison term `(F_{2N} - G_{2N} - R)(u(x))`
up to a `PieceReg` (`O_{C¹}(1/c)`).  TeX: `ctu:tip-kernel (1)`, proof Step 3 (`constant_term_universality.tex`), and the `lobe and
continuum` bullet of `cts:shifted-langer` (`constant_term_slit_strip.tex`).  Content: the lattice sites `χ̃_k` versus `a_k` and the
continuum `Θ_K` versus `G_{2N}` in the chart `σ̂` (`dM_c = dν`), `GPair`, `T_red`, `lobeTerm` and the constants versus `-R`; the
continuum side is the closed form `tau_potential_closed`, the `C¹` extensions across `ξ_*` and `Bad7` are `gpairExt_c1`, `logFexact_c1`,
`c1_log_dslope`, `dslope_c1_at`, `airyPart_c1_zero/off`. -/
def TauCoreChart : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceReg ρ₂ P Ce Cs (fun c d x => pieceTauCore P c d x - airyCoreE P c d x)

/-- **`TauCoreReg` from the chart identity**: the Airy comparison is proved (`airy_FG_value`), so only `TauCoreChart` remains. -/
theorem tauCoreReg_of_chart (h : TauCoreChart) : TauCoreReg := by
  obtain ⟨r₁, hr₁, ν₁, hν₁, H₁⟩ := h
  obtain ⟨r₂, hr₂, ν₂, hν₂, H₂⟩ := pieceReg_airyCore
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, min ν₁ ν₂, lt_min hν₁ hν₂, fun ρ₂ hρ P hP Ce Cs hCs => ?_⟩
  have := pieceReg_add (H₁ ρ₂ (hρ.trans (min_le_left _ _)) P (hP.trans (min_le_left _ _)) Ce Cs hCs)
    (H₂ ρ₂ (hρ.trans (min_le_right _ _)) P (hP.trans (min_le_right _ _)) Ce Cs hCs)
  have e : (fun c d x => (pieceTauCore P c d x - airyCoreE P c d x) + airyCoreE P c d x) = pieceTauCore P := by
    funext c d x; ring
  rw [e] at this
  exact this

/-- `pieceReg_tau`, conditional on the chart identity only (`pieceReg_tail` and `tauTailReg` are proved). -/
theorem pieceReg_tau_of_chart (hT : TauTailReg) (h : TauCoreChart) :
    ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
      ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceReg ρ₂ P Ce Cs (pieceFTau P) :=
  pieceReg_tau hT (tauCoreReg_of_chart h)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_airyCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_airyCore

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauCoreReg_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauCoreReg_of_chart

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The Airy comparison term `(F_{2N} - G_{2N} - R)(u(x))`, `u = -κ σ̂(x)`. -/
noncomputable def airyCoreEOf (D : OuterTipDatum) (P : UpperParams) (c _d x : ℝ) : ℝ :=
  airyEK (2 * Nsplit P.toCutoffParams c) (-(kappaComb * sigmaHatOf D P.toCutoffParams c x))




/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`PieceReg` for the Airy comparison term** on a window with `WindowGeo`. -/
theorem pieceReg_airyCore_of_geoOf (D : UpperDatum) (P : UpperParams) (Ce Cs : ℝ) (r B c1g : ℝ) (hB : 0 < B) (hc1g : 1 ≤ c1g)
    (hgeo : WindowGeoOf D.toOuterTipDatum P r B c1g) : ∀ ρ₂ : ℝ, ρ₂ ≤ r → PieceRegOf D ρ₂ P Ce Cs (airyCoreEOf D.toOuterTipDatum P) := by
  intro ρ₂ hρ₂
  obtain ⟨CA, hCA, K0, hK0, hAiry⟩ := airy_FG_value
  obtain ⟨Cη, hCη, hη⟩ := airyZero_cell
  obtain ⟨K1, hK1, hK1'⟩ := exists_K0 hCη
  obtain ⟨N1, hN1⟩ := airyZero_window_ge
  have hν0 := P.toCutoffParams.ν0_pos
  have hk := kTip_pos
  have hκ := kappaComb_pos
  set ν := P.toCutoffParams.ν0 with hνdef
  set Mx : ℝ := max (max (K0 : ℝ) (K1 : ℝ)) (N1 : ℝ) with hMx
  have hMx0 : 0 ≤ Mx := le_trans (Nat.cast_nonneg _) ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨CA / ν + CA * kappaComb * B * (kTip ^ (2 / 3 : ℝ) * ν ^ (-(5 / 3) : ℝ)),
    max (max 1 c1g) (max (2 / ν) (2 * Mx / ν)), by positivity,
    (le_max_left (1 : ℝ) c1g).trans (le_max_left _ _), ?_⟩
  intro c d hc hH hdisp heps hd hd3 lo hlo1 hlo2
  simp only [max_le_iff] at hc
  obtain ⟨⟨hc1, hcg⟩, hcN, hcM⟩ := hc
  have hc0 : 0 < c := by linarith
  obtain ⟨hN2, hgeo'⟩ := hgeo c hcg
  obtain ⟨hmono, hder, hcont, hge⟩ := hgeo' lo (by linarith) hlo2
  set N := Nsplit P.toCutoffParams c with hNdef
  have hNge := nsplit_ge P.toCutoffParams hcN
  set xs := xsplitOf D.toOuterTipDatum P.toCutoffParams c with hxs
  have hNM : Mx ≤ (N : ℝ) := by
    have : 2 * Mx / ν ≤ c := hcM
    rw [div_le_iff₀ hν0] at this
    linarith [hNge.2]
  have hK0N : K0 ≤ N := by
    have : (K0 : ℝ) ≤ N := (((le_max_left _ _).trans (le_max_left _ _)).trans hNM : (K0 : ℝ) ≤ N)
    exact_mod_cast this
  have hK1N : K1 ≤ N := by
    have : (K1 : ℝ) ≤ N := (((le_max_right _ _).trans (le_max_left _ _)).trans hNM : (K1 : ℝ) ≤ N)
    exact_mod_cast this
  have hN1N : N1 ≤ N := by
    have : (N1 : ℝ) ≤ N := ((le_max_right _ _).trans hNM : (N1 : ℝ) ≤ N)
    exact_mod_cast this
  set K : ℕ := 2 * N with hKdef
  have hKge : K0 ≤ K := by omega
  have hK1ge : 1 ≤ K := by have := le_trans hK0 hKge; exact this
  have hKcast : (K : ℝ) = 2 * (N : ℝ) := by rw [hKdef]; push_cast; ring
  have hKν : ν * c ≤ (K : ℝ) := by rw [hKcast]; linarith [hNge.2]
  have hKK := hK1' K (by omega)
  obtain ⟨Et, hΩ, hEeq⟩ := airyEK_c1_ext hCη hη hK1ge hKK
  set S := airyCell ((K : ℝ) + 1 / 4) with hS
  have hKS : airyKap * (K : ℝ) ^ (2 / 3 : ℝ) ≤ S :=
    airyCell_mono (a := (K : ℝ)) (by positivity) (by linarith)
  have hS0 : 0 < S := lt_of_lt_of_le (by have := airyKap_pos; have : (0 : ℝ) < K := by linarith [hKν, mul_pos hν0 hc0]
                                         positivity) hKS
  set u : ℝ → ℝ := fun x => -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) with hu
  have hwin : ∀ x ∈ Icc lo xs, -(2 / 3) * S ≤ u x := by
    intro x hx
    have h1 := hge x hx
    have h2 := hN1 N hN1N
    have : (((2 * N : ℕ) : ℝ) + 1 / 4) = (K : ℝ) + 1 / 4 := by rw [hKdef]
    rw [this] at h2
    exact h2.trans h1
  have hu' : ∀ x ∈ Icc lo xs, HasDerivAt u (-(kappaComb * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)) x :=
    fun x hx => (((hder x hx).1).const_mul kappaComb).neg
  have hEtd : ∀ x ∈ Icc lo xs, HasDerivAt Et (deriv Et (u x)) (u x) := fun x hx =>
    ((hΩ (u x) (by linarith [hwin x hx])).differentiableAt (by norm_num)).hasDerivAt
  have hnz : ∀ x ∈ Icc lo xs, ¬ Bad7Of D.toOuterTipDatum P c x → airyAi (u x) ≠ 0 := by
    intro x hx hb h0
    apply hb
    left
    have hle : u x ≤ 0 := by
      by_contra h
      exact (airyAi_pos (not_le.mp h).le).ne' h0
    obtain ⟨n, hn1, hn⟩ := exists_airyZero_eq h0 hle
    exact ⟨n, hn1, hn⟩
  set Dd : ℝ → ℝ := fun x => deriv Et (u x) * (-(kappaComb * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)) with hD
  have hfin := bad7_window_finiteOf D.toOuterTipDatum P c lo (by omega) hmono hge
  refine ⟨fun x => Et (u x), Dd, {x | x ∈ Icc lo xs ∧ Bad7Of D.toOuterTipDatum P c x}, hfin, fun x hx hb => ⟨hx, hb⟩,
    fun x hx => (((hEtd x hx).comp x (hu' x hx))).hasDerivWithinAt, ?_, ?_, ?_⟩
  · intro x hx
    have huc : ContinuousAt u x := (hu' x hx).continuousAt
    have h1 : ContinuousAt (fun y => deriv Et (u y)) x :=
      ContinuousAt.comp (f := u) (continuousAt_deriv_of_c1 (hΩ (u x) (by linarith [hwin x hx]))) huc
    exact (h1.continuousWithinAt.mul (continuousWithinAt_const.mul (hcont x hx)).neg)
  · intro x hx hb
    exact hEeq (u x) (hnz x hx hb)
  · intro x hx hxB
    have hxI : x ∈ Icc lo xs := Ioo_subset_Icc_self hx
    have hb : ¬ Bad7Of D.toOuterTipDatum P c x := fun h => hxB ⟨hxI, h⟩
    have hAi := hnz x hxI hb
    have hwx := hwin x hxI
    obtain ⟨hA1, hA2⟩ := hAiry K hKge (u x) hwx hAi
    have hS' : 0 < u x + airyCell ((K : ℝ) + 1 / 4) := by linarith
    have hdF := (airyEK_hasDerivAt K hS' hAi).comp x (hu' x hxI)
    have hFeq : airyCoreEOf D.toOuterTipDatum P c d = fun y => airyEK K (u y) := rfl
    have hdF' : HasDerivAt (fun y => airyEK K (u y)) ((2 * (∑ i ∈ Finset.range K, 1 / (u x + airyZeroAbs (i + 1)) -
        airyAi' (u x) / airyAi (u x) - airyPcl (u x) ((K : ℝ) + 1 / 4) - √(u x))) *
        (-(kappaComb * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x))) x := hdF
    rw [hFeq, hdF'.deriv]
    have hFx : |airyEK K (u x)| ≤ CA / ν / c := by
      refine hA1.trans ?_
      have : CA / (K : ℝ) ≤ CA / (ν * c) := div_le_div_of_nonneg_left hCA (by positivity) hKν
      rw [div_div]; exact this
    have hbσ := (hder x hxI).2
    have key : ∀ e σ' : ℝ, |e| ≤ CA * (K : ℝ) ^ (-(5 / 3) : ℝ) → |σ'| ≤ B / lam c →
        |e * (-(kappaComb * σ'))| ≤ CA * kappaComb * B * (kTip ^ (2 / 3 : ℝ) * ν ^ (-(5 / 3) : ℝ)) / c := by
      intro e σ' he hs
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos hκ]
      have h1 : kappaComb * |σ'| ≤ kappaComb * (B / lam c) := mul_le_mul_of_nonneg_left hs hκ.le
      have h2 := lam_inv_rate hc0 hν0 hKν
      have h3 : CA * (K : ℝ) ^ (-(5 / 3) : ℝ) * (kappaComb * (B / lam c)) =
          CA * kappaComb * B * ((lam c)⁻¹ * (K : ℝ) ^ (-(5 / 3) : ℝ)) := by
        rw [div_eq_mul_inv]; ring
      calc _ ≤ (CA * (K : ℝ) ^ (-(5 / 3) : ℝ)) * (kappaComb * (B / lam c)) :=
            mul_le_mul he h1 (by positivity) (by positivity)
        _ = CA * kappaComb * B * ((lam c)⁻¹ * (K : ℝ) ^ (-(5 / 3) : ℝ)) := h3
        _ ≤ CA * kappaComb * B * (kTip ^ (2 / 3 : ℝ) * ν ^ (-(5 / 3) : ℝ) / c) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have hDx := key _ _ hA2 hbσ
    have : (CA / ν + CA * kappaComb * B * (kTip ^ (2 / 3 : ℝ) * ν ^ (-(5 / 3) : ℝ))) / c =
        CA / ν / c + CA * kappaComb * B * (kTip ^ (2 / 3 : ℝ) * ν ^ (-(5 / 3) : ℝ)) / c := by ring
    rw [this]
    have hFx' : |airyEK K (u x)| = |airyCoreEOf D.toOuterTipDatum P c d x| := rfl
    show |airyEK K (u x)| + _ ≤ _
    linarith


/-- **`PieceReg` for the Airy comparison term, uniform** (same shape as `pieceReg_tail`). -/
theorem pieceReg_airyCoreOf (D : UpperDatum) : ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (airyCoreEOf D.toOuterTipDatum P) := by
  obtain ⟨r, hr0, -, hU⟩ := window_geo_unifOf D.toOuterTipDatum
  refine ⟨r, hr0, kTip / 10, by have := kTip_pos; positivity, fun ρ₂ hρ₂ P hP Ce Cs _ => ?_⟩
  obtain ⟨B, c1g, hB, hc1g, hgeo⟩ := hU P hP
  exact pieceReg_airyCore_of_geoOf D P Ce Cs r B c1g hB hc1g hgeo ρ₂ hρ₂


/-- **Named input (chart bookkeeping of `TauCoreReg`)**: `pieceTauCore` equals the Airy comparison term `(F_{2N} - G_{2N} - R)(u(x))`
up to a `PieceReg` (`O_{C¹}(1/c)`).  TeX: `ctu:tip-kernel (1)`, proof Step 3 (`constant_term_universality.tex`), and the `lobe and
continuum` bullet of `cts:shifted-langer` (`constant_term_slit_strip.tex`).  Content: the lattice sites `χ̃_k` versus `a_k` and the
continuum `Θ_K` versus `G_{2N}` in the chart `σ̂` (`dM_c = dν`), `GPair`, `T_red`, `lobeTerm` and the constants versus `-R`; the
continuum side is the closed form `tau_potential_closed`, the `C¹` extensions across `ξ_*` and `Bad7` are `gpairExt_c1`, `logFexact_c1`,
`c1_log_dslope`, `dslope_c1_at`, `airyPart_c1_zero/off`. -/
def TauCoreChartOf (D : UpperDatum) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (fun c d x => pieceTauCoreOf D P c d x - airyCoreEOf D.toOuterTipDatum P c d x)


/-- **`TauCoreReg` from the chart identity**: the Airy comparison is proved (`airy_FG_value`), so only `TauCoreChart` remains. -/
theorem tauCoreReg_of_chartOf (D : UpperDatum) (h : TauCoreChartOf D) : TauCoreRegOf D := by
  obtain ⟨r₁, hr₁, ν₁, hν₁, H₁⟩ := h
  obtain ⟨r₂, hr₂, ν₂, hν₂, H₂⟩ := pieceReg_airyCoreOf D
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, min ν₁ ν₂, lt_min hν₁ hν₂, fun ρ₂ hρ P hP Ce Cs hCs => ?_⟩
  have := pieceReg_addOf D (H₁ ρ₂ (hρ.trans (min_le_left _ _)) P (hP.trans (min_le_left _ _)) Ce Cs hCs)
    (H₂ ρ₂ (hρ.trans (min_le_right _ _)) P (hP.trans (min_le_right _ _)) Ce Cs hCs)
  have e : (fun c d x => (pieceTauCoreOf D P c d x - airyCoreEOf D.toOuterTipDatum P c d x) + airyCoreEOf D.toOuterTipDatum P c d x) = pieceTauCoreOf D P := by
    funext c d x; ring
  rw [e] at this
  exact this


/-- `pieceReg_tau`, conditional on the chart identity only (`pieceReg_tail` and `tauTailReg` are proved). -/
theorem pieceReg_tau_of_chartOf (D : UpperDatum) (hT : TauTailRegOf D) (h : TauCoreChartOf D) :
    ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
      ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (pieceFTauOf D P) :=
  pieceReg_tauOf D hT (tauCoreReg_of_chartOf D h)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_airyCore_of_geoOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_airyCore_of_geoOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_airyCoreOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_airyCoreOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauCoreReg_of_chartOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauCoreReg_of_chartOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_tau_of_chartOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_tau_of_chartOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
