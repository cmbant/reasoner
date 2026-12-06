module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Low
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Reg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Scale
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6S5Rate

/-!
# FIVE-U package E6, S5: `χ̃` against `χ^sh` in the real-axis comb potential

`s5_chiTilde`: for `c` large, every `x ≥ ξ_*` and every window `[a₀, 2N_split]` with `ν₀c/q ≤ a₀ ≤ N_split` (any fixed `q > 0`),
`|∫_{a₀}^{2N} (realLogT x (χ̃_a) - realLogT x (χ^sh_a)) da| ≤ K log c / c`.

The inputs are the clauses of `E1` (`taper_deriv`, `taper_zeroth`, `chiSh_sizes`, `chiSh_jet`), the `ScaleHyp` of `χ̃`
(`chiTilde_scaleHyp`) and `s5_curves` with `m = χ̃'`, `κ = (2/3)e^{-C₀}`, `e = C_e/c`: the index shift
`|χ̃_a - χ^sh_a|/χ̃'_a` is `O(1/a + c^{-2/3}a^{-1/3}) = O(1/c)` for `a ≥ ν₀c/q`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1 OuterStrip FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb

lemma rpow_third_sub {a : ℝ} (ha : 0 < a) : a ^ (2 / 3 : ℝ) / a = a ^ (-(1 / 3) : ℝ) := by
  have := Real.rpow_sub_one ha.ne' (2 / 3 : ℝ)
  rw [← this]; norm_num

lemma rate_num {ν0 c a q : ℝ} (hq : 0 < q) (hν : 0 < ν0) (hc : 1 ≤ c) (ha : ν0 * c / q ≤ a) :
    a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) ≤
      (q / ν0 + (ν0 / q) ^ (-(1 / 3) : ℝ)) / c * a ^ (-(1 / 3) : ℝ) := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have e1 : a ^ (-(4 / 3) : ℝ) = a⁻¹ * a ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ha0]; norm_num
  have e2 : a ^ (-(2 / 3) : ℝ) = a ^ (-(1 / 3) : ℝ) * a ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_add ha0]; norm_num
  have ha' : ν0 * c ≤ q * a := by rw [div_le_iff₀ hq] at ha; linarith only [ha]
  have h1 : a⁻¹ ≤ q / ν0 / c := by
    rw [inv_eq_one_div, div_div, div_le_div_iff₀ ha0 (by positivity)]
    nlinarith only [ha']
  have h2 : a ^ (-(1 / 3) : ℝ) ≤ (ν0 / q) ^ (-(1 / 3) : ℝ) * c ^ (-(1 / 3) : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hc0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [div_mul_eq_mul_div, div_le_iff₀ hq]; linarith only [ha']) (by norm_num)
  have hq' : 0 ≤ a ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg ha0.le _
  have h3 : c ^ (-(2 / 3) : ℝ) * c ^ (-(1 / 3) : ℝ) = c⁻¹ := by
    rw [← Real.rpow_add hc0, ← Real.rpow_neg_one]; norm_num
  rw [e1, e2]
  have h4 : c ^ (-(2 / 3) : ℝ) * (a ^ (-(1 / 3) : ℝ) * a ^ (-(1 / 3) : ℝ)) ≤
      c ^ (-(2 / 3) : ℝ) * ((ν0 / q) ^ (-(1 / 3) : ℝ) * c ^ (-(1 / 3) : ℝ) * a ^ (-(1 / 3) : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hq') (Real.rpow_nonneg hc0.le _)
  have h5 : c ^ (-(2 / 3) : ℝ) * ((ν0 / q) ^ (-(1 / 3) : ℝ) * c ^ (-(1 / 3) : ℝ) * a ^ (-(1 / 3) : ℝ)) =
      (ν0 / q) ^ (-(1 / 3) : ℝ) / c * a ^ (-(1 / 3) : ℝ) := by
    have : c ^ (-(2 / 3) : ℝ) * (ν0 / q) ^ (-(1 / 3) : ℝ) * c ^ (-(1 / 3) : ℝ) = (ν0 / q) ^ (-(1 / 3) : ℝ) / c := by
      rw [mul_comm (c ^ (-(2 / 3) : ℝ)), mul_assoc, h3]; ring
    calc _ = c ^ (-(2 / 3) : ℝ) * (ν0 / q) ^ (-(1 / 3) : ℝ) * c ^ (-(1 / 3) : ℝ) * a ^ (-(1 / 3) : ℝ) := by ring
      _ = _ := by rw [this]
  have h6 : a⁻¹ * a ^ (-(1 / 3) : ℝ) ≤ q / ν0 / c * a ^ (-(1 / 3) : ℝ) := mul_le_mul_of_nonneg_right h1 hq'
  have h7 : (q / ν0 + (ν0 / q) ^ (-(1 / 3) : ℝ)) / c * a ^ (-(1 / 3) : ℝ) =
      q / ν0 / c * a ^ (-(1 / 3) : ℝ) + (ν0 / q) ^ (-(1 / 3) : ℝ) / c * a ^ (-(1 / 3) : ℝ) := by ring
  linarith only [h4, h5, h6, h7]

lemma rate_den {ν0 c a : ℝ} (hν : 0 < ν0) (hc : 1 ≤ c) (ha1 : 1 ≤ a) (ha : a ≤ 2 * ν0 * c) :
    kTip ^ (-(2 / 3) : ℝ) * (2 * ν0) ^ (-(1 / 3) : ℝ) / c ≤ lam c * a ^ (-(1 / 3) : ℝ) := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have hlam : lam c = kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) := by
    unfold lam lambdaComb
    exact Real.mul_rpow kTip_pos.le hc0.le
  have h2 : (2 * ν0) ^ (-(1 / 3) : ℝ) * c ^ (-(1 / 3) : ℝ) ≤ a ^ (-(1 / 3) : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hc0.le]
    exact Real.rpow_le_rpow_of_nonpos ha0 (by linarith) (by norm_num)
  have h3 : c ^ (-(2 / 3) : ℝ) * c ^ (-(1 / 3) : ℝ) = c⁻¹ := by
    rw [← Real.rpow_add hc0, ← Real.rpow_neg_one]; norm_num
  rw [hlam]
  have hk : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos kTip_pos _
  calc kTip ^ (-(2 / 3) : ℝ) * (2 * ν0) ^ (-(1 / 3) : ℝ) / c
      = kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) * ((2 * ν0) ^ (-(1 / 3) : ℝ) * c ^ (-(1 / 3) : ℝ)) := by
        have : c ^ (-(2 / 3) : ℝ) * c ^ (-(1 / 3) : ℝ) = c⁻¹ := h3
        calc _ = kTip ^ (-(2 / 3) : ℝ) * (2 * ν0) ^ (-(1 / 3) : ℝ) * c⁻¹ := by ring
          _ = _ := by rw [← this]; ring
    _ ≤ kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) * a ^ (-(1 / 3) : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The ratio clause of `taper_derivOf D` as two-sided bounds `xj1Of D.toOuterStripDatum/2 ≤ χ̃' ≤ (3/2) xj1Of D.toOuterStripDatum` on `Cr ≤ a ≤ 2N`,
together with `χ̃' = xj1Of D.toOuterStripDatum` beyond `2N`. -/
theorem tilde_ratioOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Cr c1 : ℝ, 0 ≤ Cr ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    (∀ a : ℝ, Cr ≤ a → a ≤ 2 * (Nsplit P c : ℝ) →
      0 < xj1Of D.toOuterStripDatum P c a ∧ xj1Of D.toOuterStripDatum P c a / 2 ≤ deriv (chiTildeOf D P c) a ∧ deriv (chiTildeOf D P c) a ≤ 3 / 2 * xj1Of D.toOuterStripDatum P c a) ∧
    (∀ a : ℝ, 2 * (Nsplit P c : ℝ) < a → deriv (chiTildeOf D P c) a = xj1Of D.toOuterStripDatum P c a) := by
  obtain ⟨Cd, hCd, c1d, hc1d, hd⟩ := taper_derivOf D P hν
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  obtain ⟨c1j, hc1j, hjet⟩ := chiShOf_jet D.toOuterStripDatum P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨4 * Cd + 1, max (max (max c1d c1x) c1j) (1 / P.ν0), by positivity,
    le_trans hc1d (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun c hc => ⟨fun a hCa haN => ?_, fun a ha => ?_⟩⟩
  · simp only [max_le_iff] at hc
    obtain ⟨⟨⟨hcd, hcx⟩, hcj⟩, hcN⟩ := hc
    have hc1 : 1 ≤ c := le_trans hc1d hcd
    have hc0 : 0 < c := by linarith
    have ha1 : 1 ≤ a := by nlinarith only [hCa, hCd]
    have ha0 : 0 < a := by linarith
    have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    have h2N : 2 * (Nsplit P c : ℝ) ≤ kTip / 5 * c := by nlinarith only [hNle, hν, hc0]
    have hak : a ≤ kTip / 4 * c := by nlinarith only [haN, h2N, hk, hc0]
    obtain ⟨-, hratio, -, -⟩ := hd c hcd a ha1 haN
    obtain ⟨-, -, -, -, -, hx0, -, -, -, -⟩ := hsz c hcx a ha1 hak
    have hders : deriv (chiShOf D.toOuterStripDatum P c) a = xj1Of D.toOuterStripDatum P c a := (hjet c hcj a (by linarith)).1.deriv
    have hsum : a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ 2 / a := by
      have e1 := rpow_le_inv_of_le ha1 (e := -2) (by norm_num)
      have e2 := rpow_le_inv_of_le ha1 (e := -(4 / 3)) (by norm_num)
      have e3 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
      have e4 : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
      have e5 : 0 ≤ a ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg ha0.le _
      have : c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ a⁻¹ := by
        calc c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ 1 * a⁻¹ := mul_le_mul e3 e2 e5 zero_le_one
          _ = a⁻¹ := one_mul _
      have h2 : 2 / a = a⁻¹ + a⁻¹ := by field_simp; ring
      rw [h2]; linarith
    have h3 : Cd * (2 / a) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ ha0]; nlinarith only [hCa, hCd]
    have hb := (abs_le.mp (hratio.trans (mul_le_mul_of_nonneg_left hsum hCd.le))).1
    have hb2 := (abs_le.mp (hratio.trans (mul_le_mul_of_nonneg_left hsum hCd.le))).2
    rw [hders] at hb hb2
    refine ⟨hx0, ?_, ?_⟩
    · have h4 : 1 / 2 ≤ deriv (chiTildeOf D P c) a / xj1Of D.toOuterStripDatum P c a := by linarith
      rw [le_div_iff₀ hx0] at h4; linarith
    · have h4 : deriv (chiTildeOf D P c) a / xj1Of D.toOuterStripDatum P c a ≤ 3 / 2 := by linarith
      rw [div_le_iff₀ hx0] at h4; linarith
  · simp only [max_le_iff] at hc
    obtain ⟨⟨⟨hcd, hcx⟩, hcj⟩, hcN⟩ := hc
    have hev : chiTildeOf D P c =ᶠ[nhds a] chiShOf D.toOuterStripDatum P c := by
      filter_upwards [Ioi_mem_nhds ha] with y hy
      unfold chiTildeOf
      rw [ite_eq_right (not_le.mpr hy)]
    rw [hev.deriv_eq]
    have hN1 : (1 : ℝ) ≤ (Nsplit P c : ℝ) := by
      have h1 : 1 ≤ P.ν0 * c := by
        rw [div_le_iff₀ P.ν0_pos] at hcN; linarith
      exact_mod_cast Nat.le_floor (by exact_mod_cast h1 : ((1 : ℕ) : ℝ) ≤ P.ν0 * c)
    exact (hjet c hcj a (by linarith)).1.deriv

/-- The ratio clause of `taper_deriv` (Virasoro specialisation). -/
theorem tilde_ratio (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Cr c1 : ℝ, 0 ≤ Cr ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    (∀ a : ℝ, Cr ≤ a → a ≤ 2 * (Nsplit P c : ℝ) →
      0 < xj1 P c a ∧ xj1 P c a / 2 ≤ deriv (chiTilde P c) a ∧ deriv (chiTilde P c) a ≤ 3 / 2 * xj1 P c a) ∧
    (∀ a : ℝ, 2 * (Nsplit P c : ℝ) < a → deriv (chiTilde P c) a = xj1 P c a) := by
  obtain ⟨Cr, c1, hCr, hc1, h⟩ := tilde_ratioOf virasoroOuterTipDatum P hν
  refine ⟨Cr, c1, hCr, hc1, fun c hc => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  have h1 := h c hc
  rw [hfun] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tilde_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tilde_ratio

/-- **S5 for the taper**: `χ̃` against `χ^sh` in the real-axis comb potential over `[a₀, 2N_split]`, `ν₀c/q ≤ a₀ ≤ N_split` (any fixed `q > 0`)
(`a₀ = K₁ + 1/2`, `K₁ = ⌊N_split/R⌋ - 1`, `q = 2R`), for every `x ≥ ξ_*`. -/
theorem s5_chiTildeOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) (q : ℝ) (hq : 0 < q) : ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar ≤ x → ∀ a0 : ℝ, P.ν0 * c / q ≤ a0 → a0 ≤ (Nsplit P c : ℝ) →
      |∫ a in a0..(2 * (Nsplit P c : ℝ)), (realLogT x (chiTildeOf D P c a) - realLogT x (chiShOf D.toOuterStripDatum P c a))| ≤
        K * (Real.log c / c) := by
  obtain ⟨C0, c1s, hc1s, hS⟩ := chiTildeOf_scaleHyp D P hν
  obtain ⟨Cr, c1r, hCr, hc1r, hrat⟩ := tilde_ratioOf D P hν
  obtain ⟨Cz, hCz, c1z, hc1z, hz⟩ := taperOf_zeroth D P hν
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  obtain ⟨c1j, hc1j, hjet⟩ := chiShOf_jet D.toOuterStripDatum P
  obtain ⟨Cx, c1g, hCx, hc1g, hg⟩ := tilde_log_derivOf D P hν
  obtain ⟨cl, hcl, hl⟩ := lam_le_of_large (show 0 < 1 / (2 * K) by positivity)
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  have hxi := xiStar_pos
  set ν0 := P.ν0 with hν0def
  set κ : ℝ := 2 / 3 * Real.exp (-C0) with hκdef
  have hκ : 0 < κ := by positivity
  set B1 : ℝ := q / ν0 + (ν0 / q) ^ (-(1 / 3) : ℝ) with hB1
  have hB1p : 0 < B1 := by positivity
  set Ce : ℝ := 2 * K * Cz * B1 with hCe
  have hCep : 0 < Ce := by positivity
  set A1 : ℝ := kTip ^ (-(2 / 3) : ℝ) * (2 * ν0) ^ (-(1 / 3) : ℝ) with hA1
  have hA1p : 0 < A1 := by positivity
  set A0 : ℝ := A1 / (2 * K) with hA0
  have hA0p : 0 < A0 := by positivity
  obtain ⟨Kr, hKr, hR⟩ := rhs_bound (κ := κ) (Ce := Ce) (A0 := A0) (Lm := 2 * ν0) hκ hCep hA0p (by positivity) (4 * q) (by positivity)
  refine ⟨Kr, max (max (max (max (max (max c1s c1r) c1z) (max c1x c1j)) (max c1g cl)) (max 3 (2 * q * (Cr + 2) / ν0)))
      (max (max (4 * Ce) (3 * Ce / κ)) (6 * q * Ce / (κ * ν0))), hKr, ?_, ?_⟩
  · have h13 : (1 : ℝ) ≤ 3 := by norm_num
    simp only [le_max_iff]; tauto
  intro c hc x hx a0 ha0 ha0N
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨⟨⟨hcs, hcr⟩, hcz⟩, ⟨hcx, hcj⟩⟩, ⟨hcg, hcl⟩⟩, ⟨hc3, hc8⟩⟩, ⟨⟨hc4, hc5⟩, hc6⟩⟩ := hc
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hS' := hS c hcs
  obtain ⟨hratI, hratO⟩ := hrat c hcr
  set N : ℝ := (Nsplit P c : ℝ) with hNdef
  have hNle : N ≤ ν0 * c := Nat.floor_le (by positivity)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have h2N : 2 * N ≤ kTip / 5 * c := by nlinarith only [hNle, hν, hc0]
  have hak : ∀ a : ℝ, a ≤ 2 * N → a ≤ kTip / 4 * c := fun a ha => by nlinarith only [ha, h2N, hk, hc0]
  have ha0q : ν0 * c ≤ q * a0 := by rw [div_le_iff₀ hq] at ha0; linarith only [ha0]
  have hρ0 : 0 < a0 / 2 := by
    have : 0 < ν0 * c / q := by positivity
    linarith
  have ha02 : Cr + 2 ≤ a0 / 2 := by
    have : 2 * q * (Cr + 2) / ν0 ≤ c := hc8
    rw [div_le_iff₀ hν0] at this
    have h3 : q * (2 * (Cr + 2)) ≤ q * a0 := by nlinarith only [this, ha0q]
    have := le_of_mul_le_mul_left h3 hq
    linarith only [this]
  have hab : a0 ≤ 2 * N := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  -- sizes on the window
  have hszI : ∀ a : ℝ, a0 ≤ a → a ≤ 2 * N → 0 < xj1Of D.toOuterStripDatum P c a ∧ K⁻¹ * epsA c a ≤ a * xj1Of D.toOuterStripDatum P c a ∧
      a * xj1Of D.toOuterStripDatum P c a ≤ K * epsA c a ∧ xiStar < chiShOf D.toOuterStripDatum P c a ∧ chiShOf D.toOuterStripDatum P c a - xiStar ≤ 1 := by
    intro a h1 h2
    have := hsz c hcx a (by linarith) (hak a h2)
    obtain ⟨h3, -, -, h4, -, h5, h6, h7, -, -⟩ := this
    exact ⟨h5, h6, h7, h3, h4⟩
  have hxl : ∀ a : ℝ, a0 ≤ a → a ≤ 2 * N → K⁻¹ * lam c * a ^ (-(1 / 3) : ℝ) ≤ xj1Of D.toOuterStripDatum P c a := by
    intro a h1 h2
    have ha0' : 0 < a := by linarith
    have h3 := (hszI a h1 h2).2.1
    unfold epsA at h3
    rw [← rpow_third_sub ha0', ← mul_div_assoc, div_le_iff₀ ha0']
    nlinarith only [h3]
  have hxu : ∀ a : ℝ, a0 ≤ a → a ≤ 2 * N → xj1Of D.toOuterStripDatum P c a ≤ K * lam c * a ^ (-(1 / 3) : ℝ) := by
    intro a h1 h2
    have ha0' : 0 < a := by linarith
    have h3 := (hszI a h1 h2).2.2.1
    unfold epsA at h3
    rw [← rpow_third_sub ha0', ← mul_div_assoc, le_div_iff₀ ha0']
    nlinarith only [h3]
  have hpl : ∀ a : ℝ, a0 ≤ a → a ≤ 2 * N → A0 / c ≤ deriv (chiTildeOf D P c) a := by
    intro a h1 h2
    have ha1 : 1 ≤ a := by linarith
    have hr := (hratI a (by linarith) h2).2.1
    have hx1 := hxl a h1 h2
    have hd := rate_den (ν0 := ν0) (a := a) hν0 hc1 ha1 (by nlinarith only [h2, hNle])
    have : A0 / c = (1 / (2 * K)) * (A1 / c) := by rw [hA0]; field_simp
    rw [this]
    have h4 : (1 / (2 * K)) * (A1 / c) ≤ (1 / (2 * K)) * (lam c * a ^ (-(1 / 3) : ℝ)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    have h5 : (1 / (2 * K)) * (lam c * a ^ (-(1 / 3) : ℝ)) = (K⁻¹ * lam c * a ^ (-(1 / 3) : ℝ)) / 2 := by
      field_simp
    linarith only [h4, h5, hr, hx1]
  have hpu : ∀ a : ℝ, a0 ≤ a → a ≤ 2 * N → deriv (chiTildeOf D P c) a ≤ 1 := by
    intro a h1 h2
    have ha1 : 1 ≤ a := by linarith
    have hr := (hratI a (by linarith) h2).2.2
    have hx1 := hxu a h1 h2
    have hq1 : a ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
    have hq0 : 0 ≤ a ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg (by linarith) _
    have hl' := hl c hcl
    have h4 : K * lam c * a ^ (-(1 / 3) : ℝ) ≤ K * lam c := by
      nlinarith only [hq1, mul_pos (by linarith : 0 < K) hlam0]
    have h5 : K * lam c ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hl' (by linarith : 0 ≤ K)
      calc K * lam c ≤ K * (1 / (2 * K)) := this
        _ = 1 / 2 := by field_simp
    linarith only [hr, hx1, h4, h5]
  have hpq : ∀ a : ℝ, a0 ≤ a → a ≤ 2 * N → |chiTildeOf D P c a - chiShOf D.toOuterStripDatum P c a| ≤ Ce / c * deriv (chiTildeOf D P c) a := by
    intro a h1 h2
    have ha1 : 1 ≤ a := by linarith
    have hzz := hz c hcz a ha1 h2
    have hrn := rate_num (ν0 := ν0) hq hν0 hc1 (show ν0 * c / q ≤ a by linarith)
    have hr := (hratI a (by linarith) h2).2.1
    have hx1 := hxl a h1 h2
    have e1 : |chiTildeOf D P c a - chiShOf D.toOuterStripDatum P c a| ≤ Cz * lam c * (B1 / c * a ^ (-(1 / 3) : ℝ)) :=
      hzz.trans (mul_le_mul_of_nonneg_left hrn (by positivity))
    have e2 : Cz * lam c * (B1 / c * a ^ (-(1 / 3) : ℝ)) = Ce / c * ((K⁻¹ * lam c * a ^ (-(1 / 3) : ℝ)) / 2) := by
      rw [hCe]; field_simp
    have e3 : Ce / c * ((K⁻¹ * lam c * a ^ (-(1 / 3) : ℝ)) / 2) ≤ Ce / c * deriv (chiTildeOf D P c) a :=
      mul_le_mul_of_nonneg_left (by linarith only [hr, hx1]) (by positivity)
    linarith only [e1, e2, e3]
  have hslope : ∀ a ∈ Icc a0 (2 * N), ∀ ξ ∈ Icc (a - a0 / 2) (a + a0 / 2),
      κ * deriv (chiTildeOf D P c) a ≤ deriv (chiTildeOf D P c) ξ ∧ κ * deriv (chiTildeOf D P c) a ≤ xj1Of D.toOuterStripDatum P c ξ := by
    intro a ha ξ hξ
    have hξa : |ξ - a| ≤ a / 2 := by
      rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2, ha.1]
    have hCrξ : Cr ≤ ξ := by linarith [hξ.1, ha.1]
    obtain ⟨hr1, -⟩ := hS'.s1_ratio (n := a) (ξ := ξ) (by linarith [ha.1]) hξa
    have hp1a : 0 ≤ deriv (chiTildeOf D P c) a := (hS'.pos a (by linarith [ha.1])).le
    have hE : 0 < Real.exp (-C0) := Real.exp_pos _
    have hk1 : κ * deriv (chiTildeOf D P c) a ≤ Real.exp (-C0) * deriv (chiTildeOf D P c) a := by
      rw [hκdef]; nlinarith only [mul_nonneg hE.le hp1a]
    refine ⟨hk1.trans hr1, ?_⟩
    by_cases hξN : ξ ≤ 2 * N
    · obtain ⟨-, -, hup⟩ := hratI ξ hCrξ hξN
      have h1 : κ * deriv (chiTildeOf D P c) a ≤ 2 / 3 * deriv (chiTildeOf D P c) ξ := by
        rw [hκdef]; nlinarith only [hr1, hE, hp1a]
      linarith only [h1, hup]
    · rw [← hratO ξ (not_le.mp hξN)]
      exact hk1.trans hr1
  have hd : ∀ ξ : ℝ, a0 - a0 / 2 ≤ ξ → ξ ≤ 2 * N + a0 / 2 →
      HasDerivAt (chiTildeOf D P c) (deriv (chiTildeOf D P c) ξ) ξ ∧ HasDerivAt (chiShOf D.toOuterStripDatum P c) (xj1Of D.toOuterStripDatum P c ξ) ξ := by
    intro ξ h1 h2
    exact ⟨hS'.d0 ξ (by linarith), (hjet c hcj ξ (by linarith)).1⟩
  have hm : ∀ a ∈ Icc a0 (2 * N), A0 / c ≤ deriv (chiTildeOf D P c) a ∧ deriv (chiTildeOf D P c) a ≤ 1 :=
    fun a ha => ⟨hpl a ha.1 ha.2, hpu a ha.1 ha.2⟩
  have hp0 : ∀ a ∈ Icc a0 (2 * N), 0 ≤ chiTildeOf D P c a := fun a ha =>
    (hxi.trans (hg c hcg a (by linarith [ha.1])).1).le
  have hq0 : ∀ a ∈ Icc a0 (2 * N), 0 ≤ chiShOf D.toOuterStripDatum P c a := fun a ha =>
    (hxi.trans (hszI a ha.1 ha.2).2.2.2.1).le
  have hce0 : 0 < Ce / c := by positivity
  have hce4 : Ce / c ≤ 1 / 4 := by rw [div_le_iff₀ hc0]; linarith
  have hD : ∫ a in a0..(2 * N), |chiTildeOf D P c a - chiShOf D.toOuterStripDatum P c a| ≤ 2 * (Ce / c) := by
    have hpc : ContinuousOn (chiTildeOf D P c) (Icc a0 (2 * N)) := fun ξ hξ =>
      (hS'.d0 ξ (by linarith [hξ.1])).continuousAt.continuousWithinAt
    have hqc : ContinuousOn (chiShOf D.toOuterStripDatum P c) (Icc a0 (2 * N)) := fun ξ hξ =>
      (hjet c hcj ξ (by linarith [hξ.1])).1.continuousAt.continuousWithinAt
    have h1 : IntervalIntegrable (fun a => |chiTildeOf D P c a - chiShOf D.toOuterStripDatum P c a|) volume a0 (2 * N) :=
      (hpc.sub hqc).abs.intervalIntegrable_of_Icc hab
    have hp1c : ContinuousOn (deriv (chiTildeOf D P c)) (Icc a0 (2 * N)) := fun ξ hξ =>
      (hS'.d1 ξ (by linarith [hξ.1])).continuousAt.continuousWithinAt
    have h2 : IntervalIntegrable (fun a => Ce / c * deriv (chiTildeOf D P c) a) volume a0 (2 * N) :=
      (continuousOn_const.mul hp1c).intervalIntegrable_of_Icc hab
    have h3 : ∫ a in a0..(2 * N), |chiTildeOf D P c a - chiShOf D.toOuterStripDatum P c a| ≤ ∫ a in a0..(2 * N), Ce / c * deriv (chiTildeOf D P c) a :=
      intervalIntegral.integral_mono_on hab h1 h2 (fun a ha => hpq a ha.1 ha.2)
    have h4 : ∫ a in a0..(2 * N), Ce / c * deriv (chiTildeOf D P c) a = Ce / c * (chiTildeOf D P c (2 * N) - chiTildeOf D P c a0) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ hξ => ?_)
        (hp1c.intervalIntegrable_of_Icc hab)
      rw [uIcc_of_le hab] at hξ
      exact hS'.d0 ξ (by linarith [hξ.1])
    have h5 : chiTildeOf D P c (2 * N) - chiTildeOf D P c a0 ≤ 2 := by
      have e1 := hpq (2 * N) hab le_rfl
      have e2 := hpu (2 * N) hab le_rfl
      have e3 := (abs_le.mp e1).2
      have e4 := (hszI (2 * N) hab le_rfl).2.2.2.2
      have e5 := hg c hcg a0 (by linarith)
      have e6 : Ce / c * deriv (chiTildeOf D P c) (2 * N) ≤ Ce / c * 1 := mul_le_mul_of_nonneg_left e2 hce0.le
      linarith only [e3, e4, e5.1, e6, hce4]
    rw [h4] at h3
    have h6 := mul_le_mul_of_nonneg_left h5 hce0.le
    linarith only [h3, h6]
  have he3 : 3 * (Ce / c) ≤ κ * (a0 / 2) := by
    have h1 : 6 * q * Ce / (κ * ν0) ≤ c := hc6
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : 3 * (Ce / c) = 3 * Ce / c := by ring
    rw [h2, div_le_iff₀ hc0]
    have s1 : κ * (ν0 * c / (2 * q)) ≤ κ * (a0 / 2) := mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ (by positivity)]; nlinarith only [ha0q, hq]) hκ.le
    have s2 : 3 * Ce ≤ κ * (ν0 * c / (2 * q)) := by
      have : κ * (ν0 * c / (2 * q)) = κ * ν0 * c / (2 * q) := by ring
      rw [this, le_div_iff₀ (by positivity)]; nlinarith only [h1]
    have s3 : κ * (ν0 * c / (2 * q)) * c ≤ κ * (a0 / 2) * c := mul_le_mul_of_nonneg_right s1 hc0.le
    have s4 : κ * (ν0 * c / (2 * q)) ≤ κ * (ν0 * c / (2 * q)) * c := by
      have : 0 ≤ κ * (ν0 * c / (2 * q)) := by positivity
      nlinarith only [this, hc1]
    linarith only [s2, s3, s4]
  have he3' : 3 * (Ce / c) ≤ κ := by
    have h1 : 3 * Ce / κ ≤ c := hc5
    rw [div_le_iff₀ hκ] at h1
    have h2 : 3 * (Ce / c) = 3 * Ce / c := by ring
    rw [h2, div_le_iff₀ hc0]; linarith
  have key := s5_curves (p := chiTildeOf D P c) (q := chiShOf D.toOuterStripDatum P c) (p1 := deriv (chiTildeOf D P c)) (q1 := xj1Of D.toOuterStripDatum P c)
    (m := deriv (chiTildeOf D P c)) (x := x) (a0 := a0) (a1 := 2 * N) (ρ0 := a0 / 2) (κ := κ) (e := Ce / c)
    (m0 := A0 / c) (D := 2 * (Ce / c)) hx hρ0 hκ hce0 hce4 he3 he3' (by positivity) hab hd hm hslope
    (fun a ha => hpq a ha.1 ha.2) hp0 hq0 hD
  refine key.trans (hR c a0 (2 * N) (a0 / 2) (2 * (Ce / c)) hc3 ?_ (by linarith) ?_ hρ0 (by positivity) le_rfl)
  · nlinarith only [hNle, hν0, hc0, ha0q, hq, ha0, hN0]
  · nlinarith only [hNle, hν0, hc0, ha0q, hq, ha0, hN0]

/-- **S5 for the taper** (Virasoro specialisation). -/
theorem s5_chiTilde (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) (q : ℝ) (hq : 0 < q) : ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar ≤ x → ∀ a0 : ℝ, P.ν0 * c / q ≤ a0 → a0 ≤ (Nsplit P c : ℝ) →
      |∫ a in a0..(2 * (Nsplit P c : ℝ)), (realLogT x (chiTilde P c a) - realLogT x (chiSh P c a))| ≤
        K * (Real.log c / c) := by
  obtain ⟨K, c1, hK, hc1, h⟩ := s5_chiTildeOf virasoroOuterTipDatum P hν q hq
  refine ⟨K, c1, hK, hc1, fun c hc x hx a0 ha0 ha0N => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  have h1 := h c hc x hx a0 ha0 ha0N
  rw [hfun] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.s5_chiTilde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s5_chiTilde

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
