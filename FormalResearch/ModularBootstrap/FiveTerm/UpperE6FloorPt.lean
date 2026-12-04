module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6ExpAssembly
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6LogAssembly
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6FloorLe
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Floor
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6S7
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipClose
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Lower

/-!
# FIVE-U package E6, S8: the Region-II floor at a non-node point

`floor_point` (`5a`): the floor `u e^{cL} ≥ combAmp (1 + ε_tip)(1 + coshm1II - cos 2π{ã})(1 - C c⁻¹ log c)` at every `x ≥ x_split`
that is not a node (`x ≠ χ̃_k`, and `cos 2πς ≠ 1` in the cell of `x`), with `C` depending on `P0` only (the comb of
`floorComb`, `log_assembly`, `exp_assembly`, `floor_of_comparison`; the relative error uses `coshm1II ≥ y_1`).  The
height comparison `hge` (`coshm1_ge_II`) and the width bound `ε' ≤ 1/8` are hypotheses (for `k ≥ 2`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb UpperDesign UpperE1 UpperE2 OuterStrip FormalResearch.Special

set_option maxHeartbeats 1000000 in
theorem floor_pointOf (D : UpperDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 →
    (∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
        Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
        coshm1II P c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) ≤ coshm1Of D P c k) →
    (∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8) →
    ∀ Dd : ℝ, 0 < Dd → ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ, |d| ≤ Dd * c ^ (-(4 / 3) : ℝ) * Real.log c →
      ∀ x : ℝ, xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x →
      (∀ k : ℕ, x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) →
      (∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        Real.cos (2 * π * ((chiTildeOf D.toOuterTipDatum P.toCutoffParams c n - x) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n)) ≠ 1) →
      uProfOf D P c d x * Real.exp (c * Lfun x) ≥
        combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x) *
          (1 + coshm1II P c x - Real.cos (2 * π * (aTildeOf D.toOuterTipDatum P.toCutoffParams c x - ⌊aTildeOf D.toOuterTipDatum P.toCutoffParams c x⌋))) *
          (1 - C * c⁻¹ * Real.log c) := by
  obtain ⟨K, Cθ, Kq, hK, hCθ, hKq, hA'⟩ := log_assemblyOf D.toOuterTipDatum P0 hν 1 zero_le_one
  obtain ⟨Kt, hKt, hth'⟩ := floorCombOf_theta D P0 hν
  obtain ⟨Ke, hKe, hex'⟩ := exp_assemblyOf D.toOuterTipDatum P0 hν
  obtain ⟨Cη, hCη, hfc'⟩ := floorCombOf_close D P0 hν
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_geOf D.toOuterTipDatum P0 hν
  obtain ⟨y1, hy1, hy1c⟩ := UpperE8.coshm1II_lower hrx
  obtain ⟨ce, hce1, hce⟩ := epsTip_le_one_far hrx
  obtain ⟨Q, c1q, hQ, hc1q, hchi⟩ := chi1Of_close D.toOuterTipDatum P0
  obtain ⟨cl, hcl1, hcl⟩ := lam_le_of_large (show 0 < rx / (2 * (Q + 1)) by positivity)
  obtain ⟨c1m, hc1m, hm⟩ := UpperE8.chiTildeOf_mono D.toOuterTipDatum P0 hν
  obtain ⟨c1a, hc1a, haT⟩ := aTildeOf_spec D.toOuterTipDatum P0 hν
  set E : ℝ := K + 2 * Kt + Cθ * Kt with hE
  have hE0 : 0 ≤ E := by positivity
  set Cf : ℝ := Ke * (1 + E) / y1 with hCf
  refine ⟨Cf, by positivity, fun P hP hge hw8 Dd hDd => ?_⟩
  subst hP
  obtain ⟨c1A, hc1A, hA⟩ := hA' P rfl
  obtain ⟨c1T, hc1T, hth⟩ := hth' P rfl
  obtain ⟨c1E, hc1E, hex⟩ := hex' P rfl
  obtain ⟨c1F, hc1F, hfc⟩ := hfc' P rfl
  obtain ⟨c1L, hc1L, hL⟩ := floorCombOf_le_epsOf D P hν hge
  obtain ⟨c1w, hc1w, hw⟩ := hw8
  have hν0 : 0 < P.ν0 := P.toCutoffParams.ν0_pos
  have hKd := P.Kδ_pos
  refine ⟨max (max (max (max (max c1A c1T) (max c1E c1F)) (max (max c1L c1w) (max c1x ce)))
    (max (max c1q cl) (max c1m c1a))) (max (max (max (16 * (E + 1) ^ 2) (4 * Dd ^ 2)) (max (10 ^ 6) ((16 * P.Kδ) ^ 2 + 1)))
    (max (4 / P.ν0 + 2) 3)), fun c hc d hd x hx hne hcos => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨⟨hcA, hcT⟩, hcE, hcF⟩, ⟨hcL, hcw⟩, hcx, hcce⟩, ⟨hcq, hccl⟩, hcm, hca⟩, ⟨⟨hcEE, hcDd⟩, hc6, hcd⟩, hc4, hc3⟩ := hc
  have hc0 : 0 < c := by linarith
  have hc1 : 1 < c := by linarith
  have hlogc : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr (by linarith [Real.exp_one_lt_d9])
  set T : ℝ := Real.log c / c with hT
  have hT0 : 0 ≤ T := by positivity
  have hcinv : c⁻¹ * Real.log c = T := by rw [hT, inv_mul_eq_div]
  -- smallness of `T` and of `d`
  have hsq : Real.log c ≤ 2 * Real.sqrt c := log_le_two_sqrt hc0
  have hsqc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
  have hsc0 : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
  have hsc : 4 * (E + 1) ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by nlinarith only [hcEE])
  have hsDd : 2 * Dd ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by nlinarith only [hcDd])
  have hTs : T ≤ 2 / Real.sqrt c := by
    rw [hT, div_le_div_iff₀ hc0 hsc0]; nlinarith only [hsq, hsqc, hsc0]
  have hET : E * T ≤ 1 / 2 := by
    have h1 : E * T ≤ E * (2 / Real.sqrt c) := mul_le_mul_of_nonneg_left hTs hE0
    have h2 : E * (2 / Real.sqrt c) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hsc0]; nlinarith only [hsc, hE0]
    linarith
  have hdc : |d| ≤ c ^ (-(1 / 3) : ℝ) := by
    refine hd.trans ?_
    have h43 : c ^ (-(4 / 3) : ℝ) = c ^ (-(1 / 3) : ℝ) * c⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    have hq0 : 0 ≤ c ^ (-(1 / 3) : ℝ) := (Real.rpow_pos_of_pos hc0 _).le
    have : Dd * Real.log c ≤ c := by
      nlinarith only [hsq, hsqc, hsDd, hDd, hsc0]
    calc Dd * c ^ (-(4 / 3) : ℝ) * Real.log c = c ^ (-(1 / 3) : ℝ) * (c⁻¹ * (Dd * Real.log c)) := by rw [h43]; ring
      _ ≤ c ^ (-(1 / 3) : ℝ) * (c⁻¹ * c) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) hq0
      _ = c ^ (-(1 / 3) : ℝ) := by rw [inv_mul_cancel₀ hc0.ne']; ring
  have hd100 : |d| ≤ 1 / 100 := by
    refine hdc.trans ?_
    have h100 : (100 : ℝ) ≤ c ^ (1 / 3 : ℝ) := by
      have h1 : ((10 : ℝ) ^ 6) ^ (1 / 3 : ℝ) ≤ c ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hc6 (by norm_num)
      have h2 : ((10 : ℝ) ^ 6) ^ (1 / 3 : ℝ) = 100 := by
        rw [show ((10 : ℝ) ^ 6) = (100 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    rw [Real.rpow_neg hc0.le]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 100) h100
    simpa using this
  -- the point
  have h2c : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 + 2 := by
      have : 0 ≤ 2 / P.ν0 := by positivity
      have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
      linarith
    linarith
  have hNge := nsplit_ge P.toCutoffParams h2c
  have hN2 : (2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have h4 : 4 ≤ P.ν0 * c := by
      have := (div_le_iff₀ hν0).mp (by linarith : 4 / P.ν0 ≤ c); linarith
    have := hNge.2
    linarith
  obtain ⟨ha1, haχ, haN⟩ := haT c hca x hx
  set a : ℝ := aTildeOf D.toOuterTipDatum P.toCutoffParams c x with ha
  set n : ℕ := ⌊a + 1 / 2⌋₊ with hn
  have hn1 : (n : ℝ) ≤ a + 1 / 2 := Nat.floor_le (by linarith)
  have hn2 : a + 1 / 2 < n + 1 := Nat.lt_floor_add_one _
  have han : |a - n| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hnN : (Nsplit P.toCutoffParams c : ℝ) ≤ n := by
    have : Nsplit P.toCutoffParams c ≤ n := Nat.le_floor (by linarith)
    exact_mod_cast this
  have hmono := (hm c hcm).1
  have hx1 : chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x := by
    rw [← haχ]; exact hmono (mem_Ici.2 (by linarith)) (mem_Ici.2 ha1) (by linarith)
  have hx2 : x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) := by
    rw [← haχ]; exact hmono (mem_Ici.2 ha1) (mem_Ici.2 (by linarith)) (by linarith)
  have hcosn := hcos n hnN hx1 hx2
  obtain ⟨hE0', hE1', -⟩ := hfc c hcF
  obtain ⟨hE3, hpos, hθh, hθT, hcost⟩ := hth c hcT n hnN
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ1 := delta_lt_quarter P.toCutoffParams hcd
  have hxξ : xiStar + rx ≤ x := le_trans (hxs c hcx) hx
  -- the log assembly
  obtain ⟨r, hr0, hBD, hlog⟩ := hA c hcA d hd100 (by simpa using hdc) x hx n hnN hx1 hx2 hcosn (floorCombOf D P c)
    (thetaOfD D.toOuterTipDatum P c (floorCombOf D P c)) 0 (fun k hk => by rw [hE0' k hk]; norm_num)
    (Finset.sum_nonpos (fun k hk => by rw [hE0' k (by have := (Finset.mem_Icc.mp hk).2; omega)]; norm_num))
    (Finset.sum_nonpos (fun k hk => by rw [hE0' k (by have := (Finset.mem_Icc.mp hk).2; omega)]; norm_num))
    hE1' hE3 hθh hpos hne
  have hεle : K * T + 2 * |thetaOfD D.toOuterTipDatum P c (floorCombOf D P c) (n : ℝ)| + Cθ * thetaCostOf D.toOuterTipDatum P c n ⌊c / Real.log c⌋₊
      (thetaOfD D.toOuterTipDatum P c (floorCombOf D P c)) + Kq * 0 ≤ E * T := by
    rw [hE]
    nlinarith only [hθT, hcost, hCθ, hT0, mul_le_mul_of_nonneg_left hcost hCθ]
  have hε0 : 0 ≤ E * T := by positivity
  have hε1 : E * T ≤ 1 := by linarith
  set L : ℝ := Real.log r - thetaPotOf D.toOuterStripDatum P.toCutoffParams c x with hLdef
  obtain ⟨hLpos, hLb⟩ := hex c hcE x hx a n (by simpa using hnN) haχ han L (E * T) hε0 hε1
    (by rw [hLdef]; exact (hlog.trans hεle))
  -- the floor
  have hxi : xiStar < x := by linarith
  obtain ⟨hTp, hTe⟩ := TXi_pos_exp hxi
  have heps0 : 0 ≤ epsTip c x := epsTip_nonneg hxi hc0
  set G : ℝ := 2 * TXi x ^ (-(3 / 2) : ℝ) * (1 + epsTip c x) with hG
  have hG0 : 0 < G := by
    have : 0 < TXi x ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hTp _
    rw [hG]; positivity
  set B : ℝ := 1 + coshm1II P c x - Real.cos (2 * π * (a - ⌊a⌋)) with hB
  have hyc := hy1c P c x hc1 hδ0 hδ1.le (by linarith) (hce c hcce x hxξ)
  have hBy : y1 ≤ B := by
    have := Real.cos_le_one (2 * π * (a - ⌊a⌋))
    rw [hB]; linarith
  have hexpL : Real.exp L = r * Real.exp (-thetaPotOf D.toOuterStripDatum P.toCutoffParams c x) := by
    rw [hLdef, sub_eq_add_neg, Real.exp_add, Real.exp_log hr0]
  have hLge : G * (B * (1 - Cf * T)) ≤ Real.exp L := by
    have h1 : Real.exp L / G ≥ B - Ke * (T + E * T) := by
      have := (abs_le.1 hLb).1
      have e : Real.exp L / (2 * TXi x ^ (-(3 / 2) : ℝ) * (1 + epsTip c x)) = Real.exp L / G := rfl
      rw [e] at this; linarith
    have h2 : B * (Cf * T) ≥ Ke * (T + E * T) := by
      have : Ke * (T + E * T) = Ke * (1 + E) * T := by ring
      rw [this]
      have hCy : y1 * Cf = Ke * (1 + E) := by rw [hCf]; field_simp
      have h5 : y1 * (Cf * T) ≤ B * (Cf * T) := mul_le_mul_of_nonneg_right hBy (by positivity)
      calc Ke * (1 + E) * T = y1 * (Cf * T) := by rw [← hCy]; ring
        _ ≤ _ := h5
    have h3 : B * (1 - Cf * T) ≤ Real.exp L / G := by nlinarith only [h1, h2]
    rwa [le_div_iff₀ hG0, mul_comm] at h3
  have hchi1 : chi1Of D.toOuterTipDatum P.toCutoffParams c d < x := by
    have hch := (hchi c hcq d hd100).2
    have hlam := hcl c hccl
    have : Q * lam c ≤ rx / 2 := by
      have h1 : Q * lam c ≤ Q * (rx / (2 * (Q + 1))) := mul_le_mul_of_nonneg_left hlam hQ
      have h2 : Q * (rx / (2 * (Q + 1))) ≤ rx / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hrx, hQ]
      linarith
    linarith
  have hfl := floorOf_of_comparison D P hc0 d
    (fun k hk => (hL c hcL k (by omega)).1.trans (hL c hcL k (by omega)).2)
    (fun k hk => hw c hcw k hk) hδ0 hδ1 hxi.le hchi1 (floorCombOf D P c)
    (fun k hk => (hL c hcL k (by omega)).1) (fun k hk => (hL c hcL k (by omega)).2)
    (X := G * (B * (1 - Cf * T)))
    (fun r' hr' => by
      have : r' = r := by
        have : ((r' : ℝ) : ℂ) = ((r : ℝ) : ℂ) := hr'.symm.trans hBD
        exact_mod_cast this
      rw [this, ← hexpL]; exact hLge)
  have hcomb : combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x =
      2 * ‖fDelta D.Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ * TXi x ^ (-(3 / 2) : ℝ) := rfl
  have hCT : Cf * c⁻¹ * Real.log c = Cf * T := by rw [mul_assoc, hcinv]
  rw [hcomb, hCT]
  calc _ = ‖fDelta D.Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ * (G * (B * (1 - Cf * T))) := by
        rw [hG]; ring
    _ ≤ _ := hfl

set_option maxHeartbeats 1000000 in
theorem floor_point (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 →
    (∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
        Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
        coshm1II P c (chiTilde P.toCutoffParams c k) ≤ coshm1 P c k) →
    (∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 2 ≤ k → epsPrime P c k ≤ 1 / 8) →
    ∀ D : ℝ, 0 < D → ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ, |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
      ∀ x : ℝ, xsplit P.toCutoffParams c ≤ x →
      (∀ k : ℕ, x ≠ chiTilde P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) →
      (∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n →
        chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        Real.cos (2 * π * ((chiTilde P.toCutoffParams c n - x) / deriv (chiTilde P.toCutoffParams c) n)) ≠ 1) →
      uProf P c d x * Real.exp (c * Lfun x) ≥
        combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x) *
          (1 + coshm1II P c x - Real.cos (2 * π * (aTilde P.toCutoffParams c x - ⌊aTilde P.toCutoffParams c x⌋))) *
          (1 - C * c⁻¹ * Real.log c) := by
  obtain ⟨K, Cθ, Kq, hK, hCθ, hKq, hA'⟩ := log_assembly P0 hν 1 zero_le_one
  obtain ⟨Kt, hKt, hth'⟩ := floorComb_theta P0 hν
  obtain ⟨Ke, hKe, hex'⟩ := exp_assembly P0 hν
  obtain ⟨Cη, hCη, hfc'⟩ := floorComb_close P0 hν
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_ge P0 hν
  obtain ⟨y1, hy1, hy1c⟩ := UpperE8.coshm1II_lower hrx
  obtain ⟨ce, hce1, hce⟩ := epsTip_le_one_far hrx
  obtain ⟨Q, c1q, hQ, hc1q, hchi⟩ := chi1_close P0
  obtain ⟨cl, hcl1, hcl⟩ := lam_le_of_large (show 0 < rx / (2 * (Q + 1)) by positivity)
  obtain ⟨c1m, hc1m, hm⟩ := UpperE8.chiTilde_mono P0 hν
  obtain ⟨c1a, hc1a, haT⟩ := aTilde_spec P0 hν
  set E : ℝ := K + 2 * Kt + Cθ * Kt with hE
  have hE0 : 0 ≤ E := by positivity
  set Cf : ℝ := Ke * (1 + E) / y1 with hCf
  refine ⟨Cf, by positivity, fun P hP hge hw8 D hD => ?_⟩
  subst hP
  obtain ⟨c1A, hc1A, hA⟩ := hA' P rfl
  obtain ⟨c1T, hc1T, hth⟩ := hth' P rfl
  obtain ⟨c1E, hc1E, hex⟩ := hex' P rfl
  obtain ⟨c1F, hc1F, hfc⟩ := hfc' P rfl
  obtain ⟨c1L, hc1L, hL⟩ := floorComb_le_eps P hν hge
  obtain ⟨c1w, hc1w, hw⟩ := hw8
  have hν0 : 0 < P.ν0 := P.toCutoffParams.ν0_pos
  have hKd := P.Kδ_pos
  refine ⟨max (max (max (max (max c1A c1T) (max c1E c1F)) (max (max c1L c1w) (max c1x ce)))
    (max (max c1q cl) (max c1m c1a))) (max (max (max (16 * (E + 1) ^ 2) (4 * D ^ 2)) (max (10 ^ 6) ((16 * P.Kδ) ^ 2 + 1)))
    (max (4 / P.ν0 + 2) 3)), fun c hc d hd x hx hne hcos => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨⟨hcA, hcT⟩, hcE, hcF⟩, ⟨hcL, hcw⟩, hcx, hcce⟩, ⟨hcq, hccl⟩, hcm, hca⟩, ⟨⟨hcEE, hcD⟩, hc6, hcd⟩, hc4, hc3⟩ := hc
  have hc0 : 0 < c := by linarith
  have hc1 : 1 < c := by linarith
  have hlogc : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr (by linarith [Real.exp_one_lt_d9])
  set T : ℝ := Real.log c / c with hT
  have hT0 : 0 ≤ T := by positivity
  have hcinv : c⁻¹ * Real.log c = T := by rw [hT, inv_mul_eq_div]
  -- smallness of `T` and of `d`
  have hsq : Real.log c ≤ 2 * Real.sqrt c := log_le_two_sqrt hc0
  have hsqc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
  have hsc0 : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
  have hsc : 4 * (E + 1) ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by nlinarith only [hcEE])
  have hsD : 2 * D ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by nlinarith only [hcD])
  have hTs : T ≤ 2 / Real.sqrt c := by
    rw [hT, div_le_div_iff₀ hc0 hsc0]; nlinarith only [hsq, hsqc, hsc0]
  have hET : E * T ≤ 1 / 2 := by
    have h1 : E * T ≤ E * (2 / Real.sqrt c) := mul_le_mul_of_nonneg_left hTs hE0
    have h2 : E * (2 / Real.sqrt c) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hsc0]; nlinarith only [hsc, hE0]
    linarith
  have hdc : |d| ≤ c ^ (-(1 / 3) : ℝ) := by
    refine hd.trans ?_
    have h43 : c ^ (-(4 / 3) : ℝ) = c ^ (-(1 / 3) : ℝ) * c⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    have hq0 : 0 ≤ c ^ (-(1 / 3) : ℝ) := (Real.rpow_pos_of_pos hc0 _).le
    have : D * Real.log c ≤ c := by
      nlinarith only [hsq, hsqc, hsD, hD, hsc0]
    calc D * c ^ (-(4 / 3) : ℝ) * Real.log c = c ^ (-(1 / 3) : ℝ) * (c⁻¹ * (D * Real.log c)) := by rw [h43]; ring
      _ ≤ c ^ (-(1 / 3) : ℝ) * (c⁻¹ * c) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) hq0
      _ = c ^ (-(1 / 3) : ℝ) := by rw [inv_mul_cancel₀ hc0.ne']; ring
  have hd100 : |d| ≤ 1 / 100 := by
    refine hdc.trans ?_
    have h100 : (100 : ℝ) ≤ c ^ (1 / 3 : ℝ) := by
      have h1 : ((10 : ℝ) ^ 6) ^ (1 / 3 : ℝ) ≤ c ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hc6 (by norm_num)
      have h2 : ((10 : ℝ) ^ 6) ^ (1 / 3 : ℝ) = 100 := by
        rw [show ((10 : ℝ) ^ 6) = (100 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    rw [Real.rpow_neg hc0.le]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 100) h100
    simpa using this
  -- the point
  have h2c : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 + 2 := by
      have : 0 ≤ 2 / P.ν0 := by positivity
      have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
      linarith
    linarith
  have hNge := nsplit_ge P.toCutoffParams h2c
  have hN2 : (2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have h4 : 4 ≤ P.ν0 * c := by
      have := (div_le_iff₀ hν0).mp (by linarith : 4 / P.ν0 ≤ c); linarith
    have := hNge.2
    linarith
  obtain ⟨ha1, haχ, haN⟩ := haT c hca x hx
  set a : ℝ := aTilde P.toCutoffParams c x with ha
  set n : ℕ := ⌊a + 1 / 2⌋₊ with hn
  have hn1 : (n : ℝ) ≤ a + 1 / 2 := Nat.floor_le (by linarith)
  have hn2 : a + 1 / 2 < n + 1 := Nat.lt_floor_add_one _
  have han : |a - n| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hnN : (Nsplit P.toCutoffParams c : ℝ) ≤ n := by
    have : Nsplit P.toCutoffParams c ≤ n := Nat.le_floor (by linarith)
    exact_mod_cast this
  have hmono := (hm c hcm).1
  have hx1 : chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x := by
    rw [← haχ]; exact hmono (mem_Ici.2 (by linarith)) (mem_Ici.2 ha1) (by linarith)
  have hx2 : x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) := by
    rw [← haχ]; exact hmono (mem_Ici.2 ha1) (mem_Ici.2 (by linarith)) (by linarith)
  have hcosn := hcos n hnN hx1 hx2
  obtain ⟨hE0', hE1', -⟩ := hfc c hcF
  obtain ⟨hE3, hpos, hθh, hθT, hcost⟩ := hth c hcT n hnN
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ1 := delta_lt_quarter P.toCutoffParams hcd
  have hxξ : xiStar + rx ≤ x := le_trans (hxs c hcx) hx
  -- the log assembly
  obtain ⟨r, hr0, hBD, hlog⟩ := hA c hcA d hd100 (by simpa using hdc) x hx n hnN hx1 hx2 hcosn (floorComb P c)
    (thetaOf P c (floorComb P c)) 0 (fun k hk => by rw [hE0' k hk]; norm_num)
    (Finset.sum_nonpos (fun k hk => by rw [hE0' k (by have := (Finset.mem_Icc.mp hk).2; omega)]; norm_num))
    (Finset.sum_nonpos (fun k hk => by rw [hE0' k (by have := (Finset.mem_Icc.mp hk).2; omega)]; norm_num))
    hE1' hE3 hθh hpos hne
  have hεle : K * T + 2 * |thetaOf P c (floorComb P c) (n : ℝ)| + Cθ * thetaCost P c n ⌊c / Real.log c⌋₊
      (thetaOf P c (floorComb P c)) + Kq * 0 ≤ E * T := by
    rw [hE]
    nlinarith only [hθT, hcost, hCθ, hT0, mul_le_mul_of_nonneg_left hcost hCθ]
  have hε0 : 0 ≤ E * T := by positivity
  have hε1 : E * T ≤ 1 := by linarith
  set L : ℝ := Real.log r - thetaPot P.toCutoffParams c x with hLdef
  obtain ⟨hLpos, hLb⟩ := hex c hcE x hx a n (by simpa using hnN) haχ han L (E * T) hε0 hε1
    (by rw [hLdef]; exact (hlog.trans hεle))
  -- the floor
  have hxi : xiStar < x := by linarith
  obtain ⟨hTp, hTe⟩ := TXi_pos_exp hxi
  have heps0 : 0 ≤ epsTip c x := epsTip_nonneg hxi hc0
  set G : ℝ := 2 * TXi x ^ (-(3 / 2) : ℝ) * (1 + epsTip c x) with hG
  have hG0 : 0 < G := by
    have : 0 < TXi x ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hTp _
    rw [hG]; positivity
  set B : ℝ := 1 + coshm1II P c x - Real.cos (2 * π * (a - ⌊a⌋)) with hB
  have hyc := hy1c P c x hc1 hδ0 hδ1.le (by linarith) (hce c hcce x hxξ)
  have hBy : y1 ≤ B := by
    have := Real.cos_le_one (2 * π * (a - ⌊a⌋))
    rw [hB]; linarith
  have hexpL : Real.exp L = r * Real.exp (-thetaPot P.toCutoffParams c x) := by
    rw [hLdef, sub_eq_add_neg, Real.exp_add, Real.exp_log hr0]
  have hLge : G * (B * (1 - Cf * T)) ≤ Real.exp L := by
    have h1 : Real.exp L / G ≥ B - Ke * (T + E * T) := by
      have := (abs_le.1 hLb).1
      have e : Real.exp L / (2 * TXi x ^ (-(3 / 2) : ℝ) * (1 + epsTip c x)) = Real.exp L / G := rfl
      rw [e] at this; linarith
    have h2 : B * (Cf * T) ≥ Ke * (T + E * T) := by
      have : Ke * (T + E * T) = Ke * (1 + E) * T := by ring
      rw [this]
      have hCy : y1 * Cf = Ke * (1 + E) := by rw [hCf]; field_simp
      have h5 : y1 * (Cf * T) ≤ B * (Cf * T) := mul_le_mul_of_nonneg_right hBy (by positivity)
      calc Ke * (1 + E) * T = y1 * (Cf * T) := by rw [← hCy]; ring
        _ ≤ _ := h5
    have h3 : B * (1 - Cf * T) ≤ Real.exp L / G := by nlinarith only [h1, h2]
    rwa [le_div_iff₀ hG0, mul_comm] at h3
  have hchi1 : chi1 P.toCutoffParams c d < x := by
    have hch := (hchi c hcq d hd100).2
    have hlam := hcl c hccl
    have : Q * lam c ≤ rx / 2 := by
      have h1 : Q * lam c ≤ Q * (rx / (2 * (Q + 1))) := mul_le_mul_of_nonneg_left hlam hQ
      have h2 : Q * (rx / (2 * (Q + 1))) ≤ rx / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hrx, hQ]
      linarith
    linarith
  have hfl := floor_of_comparison P hc0 d
    (fun k hk => (hL c hcL k (by omega)).1.trans (hL c hcL k (by omega)).2)
    (fun k hk => hw c hcw k hk) hδ0 hδ1 hxi.le hchi1 (floorComb P c)
    (fun k hk => (hL c hcL k (by omega)).1) (fun k hk => (hL c hcL k (by omega)).2)
    (X := G * (B * (1 - Cf * T)))
    (fun r' hr' => by
      have : r' = r := by
        have : ((r' : ℝ) : ℂ) = ((r : ℝ) : ℂ) := hr'.symm.trans hBD
        exact_mod_cast this
      rw [this, ← hexpL]; exact hLge)
  have hcomb : combAmp (delta P.toCutoffParams c) x =
      2 * ‖fDelta Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ * TXi x ^ (-(3 / 2) : ℝ) := rfl
  have hCT : Cf * c⁻¹ * Real.log c = Cf * T := by rw [mul_assoc, hcinv]
  rw [hcomb, hCT]
  calc _ = ‖fDelta Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ * (G * (B * (1 - Cf * T))) := by
        rw [hG]; ring
    _ ≤ _ := hfl

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.floor_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floor_point

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
