module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailId
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailEps
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailDeriv
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailCells
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Cov

/-!
# FIVE-U package E7, part 98: the series bounds for `pieceTauTail` (`TauTailReg`)

`tauTail_core`: for `ν₀ ≤ k_tip/10` there are `C, c₁` such that for `c ≥ c₁` the function `pieceTauTail P c d` is differentiable on
`(0, x_split]` with a derivative `D` continuous there, and `|pieceTauTail| + |D| ≤ C/c`.
The terms `gterm m` of `pieceTauTail_hasSum` have `x`-derivatives and are bounded together with their derivatives by `M'/k²`
(`k = 2N+1+m`): the pair detuning by `pair_detune_decay` and `pair_term_bound`, the cell defects by `tail_cells`; the derivative of the
series follows from `hasDerivAt_tsum_of_isPreconnected`, and `Σ_{k > 2N} k^{-2} ≤ 1/(2N) = O(1/c)`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE2 FormalResearch.ModularBootstrap.Upper.Comb

lemma inv_sq_partial (n0 : ℕ) (hn : 2 ≤ n0) (n : ℕ) :
    ∑ m ∈ Finset.range n, 1 / ((n0 : ℝ) + m) ^ 2 ≤ 1 / ((n0 : ℝ) - 1) := by
  have hn' : (2 : ℝ) ≤ n0 := by exact_mod_cast hn
  have key : ∀ n : ℕ, ∑ m ∈ Finset.range n, 1 / ((n0 : ℝ) + m) ^ 2 ≤ 1 / ((n0 : ℝ) - 1) - 1 / ((n0 : ℝ) - 1 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : (0 : ℝ) < (n0 : ℝ) - 1 + n := by have := n.cast_nonneg (α := ℝ); linarith
      have h2 : 1 / ((n0 : ℝ) + n) ^ 2 ≤ 1 / ((n0 : ℝ) - 1 + n) - 1 / ((n0 : ℝ) - 1 + (n + 1 : ℕ)) := by
        push_cast
        have h3 : (0 : ℝ) < (n0 : ℝ) + n := by linarith
        have h4 : (0 : ℝ) < (n0 : ℝ) - 1 + ((n : ℝ) + 1) := by linarith
        rw [div_sub_div _ _ h1.ne' h4.ne', div_le_div_iff₀ (pow_pos h3 2) (mul_pos h1 h4)]
        nlinarith [mul_pos h1 h3]
      linarith
  have hp : (0 : ℝ) < 1 / ((n0 : ℝ) - 1 + n) := by
    have := n.cast_nonneg (α := ℝ); apply one_div_pos.mpr; linarith
  linarith [key n]

lemma summable_inv_sq_shift (n0 : ℕ) (hn : 2 ≤ n0) :
    Summable (fun m : ℕ => 1 / ((n0 : ℝ) + m) ^ 2) ∧ ∑' m : ℕ, 1 / ((n0 : ℝ) + m) ^ 2 ≤ 1 / ((n0 : ℝ) - 1) := by
  have hs : Summable (fun m : ℕ => 1 / ((n0 : ℝ) + m) ^ 2) :=
    summable_of_sum_range_le (fun m => div_nonneg zero_le_one (sq_nonneg _)) (inv_sq_partial n0 hn)
  exact ⟨hs, hs.tsum_le_of_sum_range_le (inv_sq_partial n0 hn)⟩

lemma chiTilde_continuousAt_far (P : CutoffParams) {c : ℝ} (hc : ∀ a : ℝ, 1 ≤ a → ContinuousAt (chiSh P c) a)
    {a : ℝ} (ha : 2 * (Nsplit P c : ℝ) < a) (ha1 : 1 ≤ a) : ContinuousAt (chiTilde P c) a := by
  refine (hc a ha1).congr ?_
  exact Filter.eventuallyEq_of_mem (Ioi_mem_nhds ha) (fun y hy => (chiTilde_of_gt P c hy).symm)

/-- The derivative of the `m`-th term. -/
noncomputable def gtermD (P : UpperParams) (c : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  pairDetD (chiTilde P.toCutoffParams c ((2 * Nsplit P.toCutoffParams c + 1 + m : ℕ) : ℝ))
      (epsPrime P c (2 * Nsplit P.toCutoffParams c + 1 + m)) x +
    2 * cellRK (realLogTx x) (chiTilde P.toCutoffParams c) ((2 * Nsplit P.toCutoffParams c + 1 + m : ℕ) : ℝ)

theorem tauTail_core (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) : ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ Ce d : ℝ, HeightHyps P Ce c →
      ∃ D : ℝ → ℝ, (∀ x : ℝ, 0 < x → x ≤ xsplit P.toCutoffParams c → HasDerivAt (pieceTauTail P c d) (D x) x) ∧
        ContinuousOn D (Ioc 0 (xsplit P.toCutoffParams c)) ∧
        ∀ x : ℝ, 0 < x → x ≤ xsplit P.toCutoffParams c → |pieceTauTail P c d x| + |D x| ≤ C / c := by
  obtain ⟨q, A, θ, r, b, c1t, hq1, hA, hθ0, hθ1, hr, hb, hc1t, hT⟩ := tail_cells P.toCutoffParams hν
  obtain ⟨M, c2, hM, hc2, hpair⟩ := pair_term_bound P hθ0 hr hb
  have hpi := Real.pi_pos
  obtain ⟨Cd, hCd, hdet⟩ := pair_detune_decay (z0 := π * θ * r / 2) (by positivity)
  obtain ⟨c3, hc3, hhs⟩ := pieceTauTail_hasSum P hr
  obtain ⟨c4, hc4, hcal⟩ := chiSh_calculus P.toCutoffParams
  obtain ⟨rx, hrx, c5, hc5, hxg⟩ := xsplit_ge P.toCutoffParams hν
  have hν0 := P.ν0_pos
  set M' : ℝ := Cd * M + 2 * A with hM'
  have hM'0 : 0 ≤ M' := by positivity
  refine ⟨2 * M' / P.ν0, max (max (max c1t c2) (max c3 c4)) (max (max c5 (2 / P.ν0)) 1), by positivity,
    le_max_of_le_right (le_max_right _ _), fun c hc Ce d hH => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcA, hcB⟩, hcC, hcD⟩, ⟨hcE, hcF⟩, hcG⟩ := hc
  have hc0 : 0 < c := by linarith
  obtain ⟨hN1, hN2⟩ := nsplit_ge P.toCutoffParams hcF
  set N : ℕ := Nsplit P.toCutoffParams c with hNdef
  have hN1n : 1 ≤ N := by exact_mod_cast hN1
  set xs : ℝ := xsplit P.toCutoffParams c with hxsdef
  have hxs := hxg c hcE
  set X : ℝ := xiStar + q * (xs - xiStar) with hX
  have hxsX : xs < X := by nlinarith
  set U : Set ℝ := Ioo 0 X with hU
  have hUo : IsOpen U := isOpen_Ioo
  have hU0 : ∀ x ∈ U, 0 < x := fun x hx => hx.1
  have hV : ∀ x : ℝ, 0 < x → x ≤ xs → x ∈ U := fun x hx hxx => ⟨hx, lt_of_le_of_lt hxx hxsX⟩
  have hjet : ∀ a : ℝ, 1 ≤ a → ContinuousAt (chiSh P.toCutoffParams c) a := fun a ha =>
    ((hcal c hcD).1 a (by linarith)).1.continuousAt
  -- notation for the sites
  set kk : ℕ → ℕ := fun m => 2 * N + 1 + m with hkk
  have hkR : ∀ m : ℕ, ((kk m : ℕ) : ℝ) = ((2 * N + 1 : ℕ) : ℝ) + m := fun m => by simp only [hkk]; push_cast; ring
  have hkpos : ∀ m : ℕ, (0 : ℝ) < ((kk m : ℕ) : ℝ) := fun m => by
    have := hkR m; have : (0 : ℝ) ≤ N := N.cast_nonneg
    have h2 : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast at *; linarith
  -- separation data at `x ∈ U`
  have hTx : ∀ x ∈ U, (∀ t : ℝ, 2 * (N : ℝ) + 1 / 2 ≤ t →
        x < chiTilde P.toCutoffParams c t ∧
          θ * (chiTilde P.toCutoffParams c t - xiStar) ≤ chiTilde P.toCutoffParams c t - x ∧
          θ * (chiTilde P.toCutoffParams c t - xiStar) ≤ x + chiTilde P.toCutoffParams c t ∧
          r ≤ chiTilde P.toCutoffParams c t - xiStar ∧
          (t / (N : ℝ)) ^ b * r ≤ chiTilde P.toCutoffParams c t - xiStar) ∧
      ∀ m : ℕ, |cellRK (realLogT x) (chiTilde P.toCutoffParams c) (((2 * N + 1 : ℕ) : ℝ) + m)| ≤
            A / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2 ∧
          |cellRK (realLogTx x) (chiTilde P.toCutoffParams c) (((2 * N + 1 : ℕ) : ℝ) + m)| ≤
            A / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2 :=
    fun x hx => hT c hcA x hx.1 hx.2.le
  have hsepk : ∀ x ∈ U, ∀ k : ℕ, 2 * N + 1 ≤ k →
      θ * (chiTilde P.toCutoffParams c k - xiStar) ≤ chiTilde P.toCutoffParams c k - x ∧
        θ * (chiTilde P.toCutoffParams c k - xiStar) ≤ x + chiTilde P.toCutoffParams c k ∧
        r ≤ chiTilde P.toCutoffParams c k - xiStar ∧
        ((k : ℝ) / (N : ℝ)) ^ b * r ≤ chiTilde P.toCutoffParams c k - xiStar := by
    intro x hx k hk
    have hk' : 2 * (N : ℝ) + 1 / 2 ≤ k := by
      have : ((2 * N + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      push_cast at this; linarith
    obtain ⟨-, h2, h3, h4, h5⟩ := (hTx x hx).1 k hk'
    exact ⟨h2, h3, h4, h5⟩
  have hterm : ∀ x ∈ U, ∀ m : ℕ,
      HasDerivAt (fun x' => gterm P c m x') (gtermD P c m x) x ∧
      |gterm P c m x| ≤ M' / ((kk m : ℕ) : ℝ) ^ 2 ∧ |gtermD P c m x| ≤ M' / ((kk m : ℕ) : ℝ) ^ 2 ∧
      ContinuousAt (gtermD P c m) x ∧ 0 < epsPrime P c (kk m) ∧ epsPrime P c (kk m) ≤ 1 / 8 := by
    intro x hx m
    have hk : 2 * N + 1 ≤ kk m := by simp only [hkk]; omega
    have hkp := hkpos m
    obtain ⟨hε0, hε8, hbd⟩ := hpair c hcB Ce hH x (hsepk x hx) (kk m) hk
    have hk2 : 2 * (N : ℝ) + 1 ≤ ((kk m : ℕ) : ℝ) := by
      rw [hkR m]; push_cast; have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith
    have hk' : 2 * (N : ℝ) + 1 / 2 ≤ ((kk m : ℕ) : ℝ) := by linarith
    obtain ⟨hlt, h2, h3, h4, -⟩ := (hTx x hx).1 _ hk'
    obtain ⟨hc1, hc2'⟩ := (hTx x hx).2 m
    rw [← hkR m] at hc1 hc2'
    set χ : ℝ := chiTilde P.toCutoffParams c ((kk m : ℕ) : ℝ) with hχ
    set ε : ℝ := epsPrime P c (kk m) with hε
    have hθr : θ * r ≤ θ * (χ - xiStar) := mul_le_mul_of_nonneg_left h4 hθ0.le
    have hχ0 : 0 ≤ χ := by linarith [xiStar_pos]
    have hd := hdet χ ε x (by rw [abs_of_pos hε0]; exact hε8) hx.1 hχ0
      (by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
        have : π * (θ * r) ≤ π * (χ - x) := mul_le_mul_of_nonneg_left (by linarith) hpi.le
        linarith)
      (by
        have : π * (θ * r) ≤ π * (x + χ) := mul_le_mul_of_nonneg_left (by linarith) hpi.le
        linarith)
    obtain ⟨hdd, hval, hdval⟩ := hd
    have hSb : ε ^ 2 * (1 / Real.sinh (π * (x - χ) / 2) ^ 2 + 1 / Real.sinh (π * (x + χ) / 2) ^ 2) ≤
        M / ((kk m : ℕ) : ℝ) ^ 2 := hbd
    have hCM : Cd * ε ^ 2 * (1 / Real.sinh (π * (x - χ) / 2) ^ 2 + 1 / Real.sinh (π * (x + χ) / 2) ^ 2) ≤
        Cd * M / ((kk m : ℕ) : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hSb hCd
      calc _ = Cd * (ε ^ 2 * (1 / Real.sinh (π * (x - χ) / 2) ^ 2 + 1 / Real.sinh (π * (x + χ) / 2) ^ 2)) := by ring
        _ ≤ Cd * (M / ((kk m : ℕ) : ℝ) ^ 2) := this
        _ = _ := by ring
    -- cells
    have hs_cont : ContinuousOn (chiTilde P.toCutoffParams c)
        (Icc (((kk m : ℕ) : ℝ) - 1 / 2) (((kk m : ℕ) : ℝ) + 1 / 2)) := by
      intro t ht
      have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1n
      have ht1 : 2 * (N : ℝ) < t := by linarith [ht.1]
      have ht2 : (1 : ℝ) ≤ t := by linarith [ht.1]
      exact (chiTilde_continuousAt_far P.toCutoffParams hjet ht1 ht2).continuousWithinAt
    have hsep' : ∀ x' ∈ U, ∀ t ∈ Icc (((kk m : ℕ) : ℝ) - 1 / 2) (((kk m : ℕ) : ℝ) + 1 / 2),
        x' + θ * r ≤ chiTilde P.toCutoffParams c t := by
      intro x' hx' t ht
      have ht' : 2 * (N : ℝ) + 1 / 2 ≤ t := by linarith [ht.1]
      obtain ⟨-, g2, -, g4, -⟩ := (hTx x' hx').1 t ht'
      have := mul_le_mul_of_nonneg_left g4 hθ0.le
      linarith
    obtain ⟨hciD, hciC⟩ := cell_integral_deriv (a := ((kk m : ℕ) : ℝ) - 1 / 2) (b := ((kk m : ℕ) : ℝ) + 1 / 2)
      (ρ := θ * r) (by linarith) hs_cont hUo hU0 (by positivity) hsep' hx
    have hpt := hasDerivAt_realLogT_x hx.1 hlt
    have hcellD : HasDerivAt (fun x' => cellRK (realLogT x') (chiTilde P.toCutoffParams c) ((kk m : ℕ) : ℝ))
        (cellRK (realLogTx x) (chiTilde P.toCutoffParams c) ((kk m : ℕ) : ℝ)) x := hpt.sub hciD
    have hgD : HasDerivAt (fun x' => gterm P c m x') (gtermD P c m x) x :=
      hdd.add (hcellD.const_mul 2)
    refine ⟨hgD, ?_, ?_, ?_, hε0, hε8⟩
    · have e : gterm P c m x = (Real.log (blaschkePairQ χ ε x) - 2 * realLogT x χ) +
          2 * cellRK (realLogT x) (chiTilde P.toCutoffParams c) ((kk m : ℕ) : ℝ) := rfl
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]
      have h1 := hval.trans hCM
      have : M' / ((kk m : ℕ) : ℝ) ^ 2 = Cd * M / ((kk m : ℕ) : ℝ) ^ 2 + 2 * (A / ((kk m : ℕ) : ℝ) ^ 2) := by
        rw [hM']; ring
      rw [this]; linarith
    · have e : gtermD P c m x = pairDetD χ ε x + 2 * cellRK (realLogTx x) (chiTilde P.toCutoffParams c) ((kk m : ℕ) : ℝ) := rfl
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]
      have h1 := hdval.trans hCM
      have : M' / ((kk m : ℕ) : ℝ) ^ 2 = Cd * M / ((kk m : ℕ) : ℝ) ^ 2 + 2 * (A / ((kk m : ℕ) : ℝ) ^ 2) := by
        rw [hM']; ring
      rw [this]; linarith
    · have e : gtermD P c m = fun x' => pairDetD χ ε x' + 2 * (realLogTx x' χ -
          ∫ t in (((kk m : ℕ) : ℝ) - 1 / 2)..(((kk m : ℕ) : ℝ) + 1 / 2), realLogTx x' (chiTilde P.toCutoffParams c t)) := rfl
      rw [e]
      refine (continuousAt_pairDetD (by rw [abs_of_pos hε0]; exact hε8)
        (ne_of_lt (by linarith)) (ne_of_gt (by linarith [hx.1, hχ0]))).add ((( continuousAt_realLogTx_x hx.1 hlt).sub hciC).const_mul 2)
  obtain ⟨hsu, hsutsum⟩ := summable_inv_sq_shift (2 * N + 1) (by omega)
  have hu : Summable (fun m : ℕ => M' / ((kk m : ℕ) : ℝ) ^ 2) := by
    refine (hsu.mul_left M').congr (fun m => ?_)
    rw [hkR m]; ring
  have hutsum : ∑' m : ℕ, M' / ((kk m : ℕ) : ℝ) ^ 2 ≤ M' / (2 * N) := by
    have e : ∑' m : ℕ, M' / ((kk m : ℕ) : ℝ) ^ 2 = M' * ∑' m : ℕ, 1 / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2 := by
      rw [← tsum_mul_left]
      refine tsum_congr (fun m => ?_)
      rw [hkR m]; ring
    rw [e]
    have h2 : ((2 * N + 1 : ℕ) : ℝ) - 1 = 2 * N := by push_cast; ring
    rw [h2] at hsutsum
    calc M' * ∑' m : ℕ, 1 / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2 ≤ M' * (1 / (2 * N)) :=
          mul_le_mul_of_nonneg_left hsutsum hM'0
      _ = M' / (2 * N) := by ring
  have hid : ∀ x ∈ U, pieceTauTail P c d x = ∑' m : ℕ, gterm P c m x := by
    intro x hx
    have ha0 : 2 * (N : ℝ) + 1 / 2 ≤ 2 * (N : ℝ) + 1 / 2 := le_rfl
    obtain ⟨hxlt, -, -, hrr, -⟩ := (hTx x hx).1 _ ha0
    have hYdef : pieceYc P.toCutoffParams c = chiTilde P.toCutoffParams c (2 * (N : ℝ) + 1 / 2) := by
      unfold pieceYc
      rw [chiTilde_of_gt P.toCutoffParams c (by linarith)]
    have hsum : Summable (fun m : ℕ => gterm P c m x) :=
      Summable.of_norm_bounded hu (fun m => by rw [Real.norm_eq_abs]; exact (hterm x hx m).2.1)
    have h0 : ∀ k : ℕ, 2 * N + 1 ≤ k → 0 < epsPrime P c k := fun k hk =>
      (hpair c hcB Ce hH x (hsepk x hx) k hk).1
    have h8 : ∀ k : ℕ, 2 ≤ k → epsPrime P c k ≤ 1 / 8 := fun k hk => (hH.1 k hk).2.2.2
    exact (hhs c hcC d x hN1n hx.1 (by rw [hYdef]; exact hxlt) (by rw [hYdef]; linarith) h0 h8 hsum).tsum_eq.symm
  have hx0 : X / 2 ∈ U := by
    have : 0 < X := by linarith [lt_of_le_of_lt (by linarith [xiStar_pos, hrx] : (0 : ℝ) ≤ xs) hxsX]
    exact ⟨by positivity, by linarith⟩
  have hderiv : ∀ x ∈ U, HasDerivAt (fun z => ∑' m : ℕ, gterm P c m z) (∑' m : ℕ, gtermD P c m x) x := by
    intro x hx
    refine hasDerivAt_tsum_of_isPreconnected hu hUo isPreconnected_Ioo
      (g := fun m z => gterm P c m z) (g' := fun m z => gtermD P c m z)
      (fun m y hy => (hterm y hy m).1) (fun m y hy => ?_) hx0
      (Summable.of_norm_bounded hu (fun m => by rw [Real.norm_eq_abs]; exact (hterm _ hx0 m).2.1)) hx
    rw [Real.norm_eq_abs]; exact (hterm y hy m).2.2.1
  refine ⟨fun x => ∑' m : ℕ, gtermD P c m x, ?_, ?_, ?_⟩
  · intro x hx hxx
    have hxU := hV x hx hxx
    exact (hderiv x hxU).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hUo.mem_nhds hxU) (fun y hy => hid y hy))
  · refine (continuousOn_tsum (u := fun m : ℕ => M' / ((kk m : ℕ) : ℝ) ^ 2)
      (fun m => fun x hx => (hterm x hx m).2.2.2.1.continuousWithinAt) hu
      (fun m x hx => ?_)).mono (fun x hx => hV x hx.1 hx.2)
    rw [Real.norm_eq_abs]; exact (hterm x hx m).2.2.1
  · intro x hx hxx
    have hxU := hV x hx hxx
    have hbF : |pieceTauTail P c d x| ≤ M' / (2 * N) := by
      rw [hid x hxU]
      have key : ‖∑' m : ℕ, gterm P c m x‖ ≤ ∑' m : ℕ, M' / ((kk m : ℕ) : ℝ) ^ 2 :=
        tsum_of_norm_bounded hu.hasSum (fun m => by rw [Real.norm_eq_abs]; exact (hterm x hxU m).2.1)
      rw [Real.norm_eq_abs] at key; exact key.trans hutsum
    have hbD : |∑' m : ℕ, gtermD P c m x| ≤ M' / (2 * N) := by
      have key : ‖∑' m : ℕ, gtermD P c m x‖ ≤ ∑' m : ℕ, M' / ((kk m : ℕ) : ℝ) ^ 2 :=
        tsum_of_norm_bounded hu.hasSum (fun m => by rw [Real.norm_eq_abs]; exact (hterm x hxU m).2.2.1)
      rw [Real.norm_eq_abs] at key; exact key.trans hutsum
    have hN2' : P.ν0 * c ≤ 2 * N := by linarith
    have hNp : (0 : ℝ) < 2 * N := by linarith
    have h3 : M' / (2 * N) ≤ M' / (P.ν0 * c) := div_le_div_of_nonneg_left hM'0 (by positivity) hN2'
    calc |pieceTauTail P c d x| + |∑' m : ℕ, gtermD P c m x| ≤ M' / (P.ν0 * c) + M' / (P.ν0 * c) := by linarith
      _ = 2 * M' / P.ν0 / c := by field_simp; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauTail_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauTail_core

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

lemma chiTilde_continuousAt_farOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : ∀ a : ℝ, 1 ≤ a → ContinuousAt (chiShOf D.toOuterStripDatum P c) a)
    {a : ℝ} (ha : 2 * (Nsplit P c : ℝ) < a) (ha1 : 1 ≤ a) : ContinuousAt (chiTildeOf D P c) a := by
  refine (hc a ha1).congr ?_
  exact Filter.eventuallyEq_of_mem (Ioi_mem_nhds ha) (fun y hy => (chiTilde_of_gtOf D P c hy).symm)




/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The derivative of the `m`-th term. -/
noncomputable def gtermDOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  pairDetD (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((2 * Nsplit P.toCutoffParams c + 1 + m : ℕ) : ℝ))
      (epsPrimeOf D P c (2 * Nsplit P.toCutoffParams c + 1 + m)) x +
    2 * cellRK (realLogTx x) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) ((2 * Nsplit P.toCutoffParams c + 1 + m : ℕ) : ℝ)


theorem tauTail_coreOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) : ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ Ce d : ℝ, HeightHypsOf D P Ce c →
      ∃ Dd : ℝ → ℝ, (∀ x : ℝ, 0 < x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → HasDerivAt (pieceTauTailOf D P c d) (Dd x) x) ∧
        ContinuousOn Dd (Ioc 0 (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) ∧
        ∀ x : ℝ, 0 < x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → |pieceTauTailOf D P c d x| + |Dd x| ≤ C / c := by
  obtain ⟨q, A, θ, r, b, c1t, hq1, hA, hθ0, hθ1, hr, hb, hc1t, hT⟩ := tail_cellsOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨M, c2, hM, hc2, hpair⟩ := pair_term_boundOf D P hθ0 hr hb
  have hpi := Real.pi_pos
  obtain ⟨Cd, hCd, hdet⟩ := pair_detune_decay (z0 := π * θ * r / 2) (by positivity)
  obtain ⟨c3, hc3, hhs⟩ := pieceTauTail_hasSumOf D P hr
  obtain ⟨c4, hc4, hcal⟩ := chiShOf_calculus D.toOuterStripDatum P.toCutoffParams
  obtain ⟨rx, hrx, c5, hc5, hxg⟩ := xsplit_geOf D.toOuterTipDatum P.toCutoffParams hν
  have hν0 := P.ν0_pos
  set M' : ℝ := Cd * M + 2 * A with hM'
  have hM'0 : 0 ≤ M' := by positivity
  refine ⟨2 * M' / P.ν0, max (max (max c1t c2) (max c3 c4)) (max (max c5 (2 / P.ν0)) 1), by positivity,
    le_max_of_le_right (le_max_right _ _), fun c hc Ce d hH => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcA, hcB⟩, hcC, hcD⟩, ⟨hcE, hcF⟩, hcG⟩ := hc
  have hc0 : 0 < c := by linarith
  obtain ⟨hN1, hN2⟩ := nsplit_ge P.toCutoffParams hcF
  set N : ℕ := Nsplit P.toCutoffParams c with hNdef
  have hN1n : 1 ≤ N := by exact_mod_cast hN1
  set xs : ℝ := xsplitOf D.toOuterTipDatum P.toCutoffParams c with hxsdef
  have hxs := hxg c hcE
  set X : ℝ := xiStar + q * (xs - xiStar) with hX
  have hxsX : xs < X := by nlinarith
  set U : Set ℝ := Ioo 0 X with hU
  have hUo : IsOpen U := isOpen_Ioo
  have hU0 : ∀ x ∈ U, 0 < x := fun x hx => hx.1
  have hV : ∀ x : ℝ, 0 < x → x ≤ xs → x ∈ U := fun x hx hxx => ⟨hx, lt_of_le_of_lt hxx hxsX⟩
  have hjet : ∀ a : ℝ, 1 ≤ a → ContinuousAt (chiShOf D.toOuterStripDatum P.toCutoffParams c) a := fun a ha =>
    ((hcal c hcD).1 a (by linarith)).1.continuousAt
  -- notation for the sites
  set kk : ℕ → ℕ := fun m => 2 * N + 1 + m with hkk
  have hkR : ∀ m : ℕ, ((kk m : ℕ) : ℝ) = ((2 * N + 1 : ℕ) : ℝ) + m := fun m => by simp only [hkk]; push_cast; ring
  have hkpos : ∀ m : ℕ, (0 : ℝ) < ((kk m : ℕ) : ℝ) := fun m => by
    have := hkR m; have : (0 : ℝ) ≤ N := N.cast_nonneg
    have h2 : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast at *; linarith
  -- separation data at `x ∈ U`
  have hTx : ∀ x ∈ U, (∀ t : ℝ, 2 * (N : ℝ) + 1 / 2 ≤ t →
        x < chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ∧
          θ * (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t - xiStar) ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c t - x ∧
          θ * (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t - xiStar) ≤ x + chiTildeOf D.toOuterTipDatum P.toCutoffParams c t ∧
          r ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c t - xiStar ∧
          (t / (N : ℝ)) ^ b * r ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c t - xiStar) ∧
      ∀ m : ℕ, |cellRK (realLogT x) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (((2 * N + 1 : ℕ) : ℝ) + m)| ≤
            A / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2 ∧
          |cellRK (realLogTx x) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (((2 * N + 1 : ℕ) : ℝ) + m)| ≤
            A / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2 :=
    fun x hx => hT c hcA x hx.1 hx.2.le
  have hsepk : ∀ x ∈ U, ∀ k : ℕ, 2 * N + 1 ≤ k →
      θ * (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k - xiStar) ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c k - x ∧
        θ * (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k - xiStar) ≤ x + chiTildeOf D.toOuterTipDatum P.toCutoffParams c k ∧
        r ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c k - xiStar ∧
        ((k : ℝ) / (N : ℝ)) ^ b * r ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c k - xiStar := by
    intro x hx k hk
    have hk' : 2 * (N : ℝ) + 1 / 2 ≤ k := by
      have : ((2 * N + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      push_cast at this; linarith
    obtain ⟨-, h2, h3, h4, h5⟩ := (hTx x hx).1 k hk'
    exact ⟨h2, h3, h4, h5⟩
  have hterm : ∀ x ∈ U, ∀ m : ℕ,
      HasDerivAt (fun x' => gtermOf D P c m x') (gtermDOf D P c m x) x ∧
      |gtermOf D P c m x| ≤ M' / ((kk m : ℕ) : ℝ) ^ 2 ∧ |gtermDOf D P c m x| ≤ M' / ((kk m : ℕ) : ℝ) ^ 2 ∧
      ContinuousAt (gtermDOf D P c m) x ∧ 0 < epsPrimeOf D P c (kk m) ∧ epsPrimeOf D P c (kk m) ≤ 1 / 8 := by
    intro x hx m
    have hk : 2 * N + 1 ≤ kk m := by simp only [hkk]; omega
    have hkp := hkpos m
    obtain ⟨hε0, hε8, hbd⟩ := hpair c hcB Ce hH x (hsepk x hx) (kk m) hk
    have hk2 : 2 * (N : ℝ) + 1 ≤ ((kk m : ℕ) : ℝ) := by
      rw [hkR m]; push_cast; have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith
    have hk' : 2 * (N : ℝ) + 1 / 2 ≤ ((kk m : ℕ) : ℝ) := by linarith
    obtain ⟨hlt, h2, h3, h4, -⟩ := (hTx x hx).1 _ hk'
    obtain ⟨hc1, hc2'⟩ := (hTx x hx).2 m
    rw [← hkR m] at hc1 hc2'
    set χ : ℝ := chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((kk m : ℕ) : ℝ) with hχ
    set ε : ℝ := epsPrimeOf D P c (kk m) with hε
    have hθr : θ * r ≤ θ * (χ - xiStar) := mul_le_mul_of_nonneg_left h4 hθ0.le
    have hχ0 : 0 ≤ χ := by linarith [xiStar_pos]
    have hd := hdet χ ε x (by rw [abs_of_pos hε0]; exact hε8) hx.1 hχ0
      (by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
        have : π * (θ * r) ≤ π * (χ - x) := mul_le_mul_of_nonneg_left (by linarith) hpi.le
        linarith)
      (by
        have : π * (θ * r) ≤ π * (x + χ) := mul_le_mul_of_nonneg_left (by linarith) hpi.le
        linarith)
    obtain ⟨hdd, hval, hdval⟩ := hd
    have hSb : ε ^ 2 * (1 / Real.sinh (π * (x - χ) / 2) ^ 2 + 1 / Real.sinh (π * (x + χ) / 2) ^ 2) ≤
        M / ((kk m : ℕ) : ℝ) ^ 2 := hbd
    have hCM : Cd * ε ^ 2 * (1 / Real.sinh (π * (x - χ) / 2) ^ 2 + 1 / Real.sinh (π * (x + χ) / 2) ^ 2) ≤
        Cd * M / ((kk m : ℕ) : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hSb hCd
      calc _ = Cd * (ε ^ 2 * (1 / Real.sinh (π * (x - χ) / 2) ^ 2 + 1 / Real.sinh (π * (x + χ) / 2) ^ 2)) := by ring
        _ ≤ Cd * (M / ((kk m : ℕ) : ℝ) ^ 2) := this
        _ = _ := by ring
    -- cells
    have hs_cont : ContinuousOn (chiTildeOf D.toOuterTipDatum P.toCutoffParams c)
        (Icc (((kk m : ℕ) : ℝ) - 1 / 2) (((kk m : ℕ) : ℝ) + 1 / 2)) := by
      intro t ht
      have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1n
      have ht1 : 2 * (N : ℝ) < t := by linarith [ht.1]
      have ht2 : (1 : ℝ) ≤ t := by linarith [ht.1]
      exact (chiTilde_continuousAt_farOf D.toOuterTipDatum P.toCutoffParams hjet ht1 ht2).continuousWithinAt
    have hsep' : ∀ x' ∈ U, ∀ t ∈ Icc (((kk m : ℕ) : ℝ) - 1 / 2) (((kk m : ℕ) : ℝ) + 1 / 2),
        x' + θ * r ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c t := by
      intro x' hx' t ht
      have ht' : 2 * (N : ℝ) + 1 / 2 ≤ t := by linarith [ht.1]
      obtain ⟨-, g2, -, g4, -⟩ := (hTx x' hx').1 t ht'
      have := mul_le_mul_of_nonneg_left g4 hθ0.le
      linarith
    obtain ⟨hciD, hciC⟩ := cell_integral_deriv (a := ((kk m : ℕ) : ℝ) - 1 / 2) (b := ((kk m : ℕ) : ℝ) + 1 / 2)
      (ρ := θ * r) (by linarith) hs_cont hUo hU0 (by positivity) hsep' hx
    have hpt := hasDerivAt_realLogT_x hx.1 hlt
    have hcellD : HasDerivAt (fun x' => cellRK (realLogT x') (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) ((kk m : ℕ) : ℝ))
        (cellRK (realLogTx x) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) ((kk m : ℕ) : ℝ)) x := hpt.sub hciD
    have hgD : HasDerivAt (fun x' => gtermOf D P c m x') (gtermDOf D P c m x) x :=
      hdd.add (hcellD.const_mul 2)
    refine ⟨hgD, ?_, ?_, ?_, hε0, hε8⟩
    · have e : gtermOf D P c m x = (Real.log (blaschkePairQ χ ε x) - 2 * realLogT x χ) +
          2 * cellRK (realLogT x) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) ((kk m : ℕ) : ℝ) := rfl
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]
      have h1 := hval.trans hCM
      have : M' / ((kk m : ℕ) : ℝ) ^ 2 = Cd * M / ((kk m : ℕ) : ℝ) ^ 2 + 2 * (A / ((kk m : ℕ) : ℝ) ^ 2) := by
        rw [hM']; ring
      rw [this]; linarith
    · have e : gtermDOf D P c m x = pairDetD χ ε x + 2 * cellRK (realLogTx x) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) ((kk m : ℕ) : ℝ) := rfl
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]
      have h1 := hdval.trans hCM
      have : M' / ((kk m : ℕ) : ℝ) ^ 2 = Cd * M / ((kk m : ℕ) : ℝ) ^ 2 + 2 * (A / ((kk m : ℕ) : ℝ) ^ 2) := by
        rw [hM']; ring
      rw [this]; linarith
    · have e : gtermDOf D P c m = fun x' => pairDetD χ ε x' + 2 * (realLogTx x' χ -
          ∫ t in (((kk m : ℕ) : ℝ) - 1 / 2)..(((kk m : ℕ) : ℝ) + 1 / 2), realLogTx x' (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t)) := rfl
      rw [e]
      refine (continuousAt_pairDetD (by rw [abs_of_pos hε0]; exact hε8)
        (ne_of_lt (by linarith)) (ne_of_gt (by linarith [hx.1, hχ0]))).add ((( continuousAt_realLogTx_x hx.1 hlt).sub hciC).const_mul 2)
  obtain ⟨hsu, hsutsum⟩ := summable_inv_sq_shift (2 * N + 1) (by omega)
  have hu : Summable (fun m : ℕ => M' / ((kk m : ℕ) : ℝ) ^ 2) := by
    refine (hsu.mul_left M').congr (fun m => ?_)
    rw [hkR m]; ring
  have hutsum : ∑' m : ℕ, M' / ((kk m : ℕ) : ℝ) ^ 2 ≤ M' / (2 * N) := by
    have e : ∑' m : ℕ, M' / ((kk m : ℕ) : ℝ) ^ 2 = M' * ∑' m : ℕ, 1 / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2 := by
      rw [← tsum_mul_left]
      refine tsum_congr (fun m => ?_)
      rw [hkR m]; ring
    rw [e]
    have h2 : ((2 * N + 1 : ℕ) : ℝ) - 1 = 2 * N := by push_cast; ring
    rw [h2] at hsutsum
    calc M' * ∑' m : ℕ, 1 / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2 ≤ M' * (1 / (2 * N)) :=
          mul_le_mul_of_nonneg_left hsutsum hM'0
      _ = M' / (2 * N) := by ring
  have hid : ∀ x ∈ U, pieceTauTailOf D P c d x = ∑' m : ℕ, gtermOf D P c m x := by
    intro x hx
    have ha0 : 2 * (N : ℝ) + 1 / 2 ≤ 2 * (N : ℝ) + 1 / 2 := le_rfl
    obtain ⟨hxlt, -, -, hrr, -⟩ := (hTx x hx).1 _ ha0
    have hYdef : pieceYcOf D.toOuterTipDatum P.toCutoffParams c = chiTildeOf D.toOuterTipDatum P.toCutoffParams c (2 * (N : ℝ) + 1 / 2) := by
      unfold pieceYcOf
      rw [chiTilde_of_gtOf D.toOuterTipDatum P.toCutoffParams c (by linarith)]
    have hsum : Summable (fun m : ℕ => gtermOf D P c m x) :=
      Summable.of_norm_bounded hu (fun m => by rw [Real.norm_eq_abs]; exact (hterm x hx m).2.1)
    have h0 : ∀ k : ℕ, 2 * N + 1 ≤ k → 0 < epsPrimeOf D P c k := fun k hk =>
      (hpair c hcB Ce hH x (hsepk x hx) k hk).1
    have h8 : ∀ k : ℕ, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8 := fun k hk => (hH.1 k hk).2.2.2
    exact (hhs c hcC d x hN1n hx.1 (by rw [hYdef]; exact hxlt) (by rw [hYdef]; linarith) h0 h8 hsum).tsum_eq.symm
  have hx0 : X / 2 ∈ U := by
    have : 0 < X := by linarith [lt_of_le_of_lt (by linarith [xiStar_pos, hrx] : (0 : ℝ) ≤ xs) hxsX]
    exact ⟨by positivity, by linarith⟩
  have hderiv : ∀ x ∈ U, HasDerivAt (fun z => ∑' m : ℕ, gtermOf D P c m z) (∑' m : ℕ, gtermDOf D P c m x) x := by
    intro x hx
    refine hasDerivAt_tsum_of_isPreconnected hu hUo isPreconnected_Ioo
      (g := fun m z => gtermOf D P c m z) (g' := fun m z => gtermDOf D P c m z)
      (fun m y hy => (hterm y hy m).1) (fun m y hy => ?_) hx0
      (Summable.of_norm_bounded hu (fun m => by rw [Real.norm_eq_abs]; exact (hterm _ hx0 m).2.1)) hx
    rw [Real.norm_eq_abs]; exact (hterm y hy m).2.2.1
  refine ⟨fun x => ∑' m : ℕ, gtermDOf D P c m x, ?_, ?_, ?_⟩
  · intro x hx hxx
    have hxU := hV x hx hxx
    exact (hderiv x hxU).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hUo.mem_nhds hxU) (fun y hy => hid y hy))
  · refine (continuousOn_tsum (u := fun m : ℕ => M' / ((kk m : ℕ) : ℝ) ^ 2)
      (fun m => fun x hx => (hterm x hx m).2.2.2.1.continuousWithinAt) hu
      (fun m x hx => ?_)).mono (fun x hx => hV x hx.1 hx.2)
    rw [Real.norm_eq_abs]; exact (hterm x hx m).2.2.1
  · intro x hx hxx
    have hxU := hV x hx hxx
    have hbF : |pieceTauTailOf D P c d x| ≤ M' / (2 * N) := by
      rw [hid x hxU]
      have key : ‖∑' m : ℕ, gtermOf D P c m x‖ ≤ ∑' m : ℕ, M' / ((kk m : ℕ) : ℝ) ^ 2 :=
        tsum_of_norm_bounded hu.hasSum (fun m => by rw [Real.norm_eq_abs]; exact (hterm x hxU m).2.1)
      rw [Real.norm_eq_abs] at key; exact key.trans hutsum
    have hbD : |∑' m : ℕ, gtermDOf D P c m x| ≤ M' / (2 * N) := by
      have key : ‖∑' m : ℕ, gtermDOf D P c m x‖ ≤ ∑' m : ℕ, M' / ((kk m : ℕ) : ℝ) ^ 2 :=
        tsum_of_norm_bounded hu.hasSum (fun m => by rw [Real.norm_eq_abs]; exact (hterm x hxU m).2.2.1)
      rw [Real.norm_eq_abs] at key; exact key.trans hutsum
    have hN2' : P.ν0 * c ≤ 2 * N := by linarith
    have hNp : (0 : ℝ) < 2 * N := by linarith
    have h3 : M' / (2 * N) ≤ M' / (P.ν0 * c) := div_le_div_of_nonneg_left hM'0 (by positivity) hN2'
    calc |pieceTauTailOf D P c d x| + |∑' m : ℕ, gtermDOf D P c m x| ≤ M' / (P.ν0 * c) + M' / (P.ν0 * c) := by linarith
      _ = 2 * M' / P.ν0 / c := by field_simp; ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauTail_coreOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauTail_coreOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
