module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HeightUp

/-!
# FIVE-U assembly A4: the buffer-free mismatch `mid_0 - II_0 ≤ 6 c⁻¹ log c`

`mid0_le_II`: for `N < 2k`, `k ≤ N` the buffer-free mid height `Υ_k (R_δ(χ̃_k)(1 - e^{-A_k}) - q_sub(χ̃_k))` (the `C_I = 0` part of
`coshm1`) satisfies `mid_0 - R_δ(χ̃_k)/(1 + ε_tip(χ̃_k)) ≤ 6 c⁻¹ log c`.  This is `UpperE6.coshm1_le_II` with `C_I = 0`
(its constant `2 + 2(2 + 2 C_I A_1 + C_I A_2)` is `6`; `height_alg_up` with `C_I = 0`, `S_1 = S_2 = 0`); the proof replays the
set-up of `coshm1_le_II` without the `S_1, S_2` estimates.  Hence `coshm1II(χ̃_k) = II_0 + C_buf R ε ≥ mid_0 + (C_buf R - 6) ε`:
the sharp comb absorbs the mismatch as soon as `C_buf R_min ≥ 6`, with NO `C_I`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1

set_option maxHeartbeats 1600000 in
/-- **The buffer-free mid height over the datum `D`**: `mid0_le_II` for `UpperDatum` `D`.  The conjunct
`xiStar < χ̃_k` is returned so that the Virasoro instance can apply its bridge lemmas. -/
theorem mid0Of (D : UpperDatum) :
    ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
      ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
        Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
        xiStar < chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∧
        Upsilon c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) k *
            (Rdel (delta P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) *
                (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
                  (aOfX (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) * |airyZero k|))) -
              qSubOf D P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) -
          Rdel (delta P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) /
            (1 + epsTip c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) ≤ 6 * (c ^ (-1 : ℝ) * Real.log c) := by
  obtain ⟨Q, B3, B4, rW, hQ, hB3, hB4, hrW, hrW1, Cσ, hCσ, hfacts⟩ := mid_factsOf D
  have hkt := kTip_pos
  refine ⟨min (kTip / 10) (kTip * (rW / 8) ^ (3 / 2 : ℝ)), lt_min (by positivity) (by positivity),
    fun ν => 3 / (B3 * ((ν / 3) ^ (1 / 3 : ℝ)) ^ 2), fun P hνP hKP => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνP.trans (min_le_left _ _)
  have hu : (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ rW / 8 := by
    have h1 : P.ν0 / kTip ≤ (rW / 8) ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hkt]; have := hνP.trans (min_le_right _ _); linarith
    calc (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ ((rW / 8) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by have := P.ν0_pos; positivity) h1 (by norm_num)
      _ = rW / 8 := by rw [← Real.rpow_mul (by positivity)]; norm_num
  have hν2 : (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ 1 / 8 := by linarith only [hu, hrW1]
  have hsm : 4 * (P.ν0 / kTip) ^ (2 / 3 : ℝ) < rW := by linarith only [hu, hrW]
  obtain ⟨U0, T0, E1, c1s, hU0, hT0, hE1, hc1s, hsite⟩ := site_inputsOf D.toOuterTipDatum P.toCutoffParams hν hν2
  obtain ⟨c1a, hc1a, hf⟩ := hfacts P.toCutoffParams hν hsm
  have hν0 := P.ν0_pos
  have hK := P.Kδ_pos
  have hCb := P.one_le_Cbuf
  set ε0 : ℝ := min (1 / 2) (min (1 / (8 * Q + 1)) (min (1 / (4 * T0 + 1)) (1 / (4 * U0 * T0 + 1)))) with hε0
  have hε00 : 0 < ε0 := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨c1z, hc1z, hz⟩ := exists_rpow_neg_le (p := 1 / 3) (ε := ε0) (by norm_num) hε00
  refine ⟨6, max (max (max c1s c1a) (max c1z ((8 * P.Kδ) ^ 2 + 1))) (max (Real.exp 1 + 1) (3 * ((P.n0 : ℝ) + 1) / P.ν0)),
    by positivity, ?_, fun c hc k h2k hkN => ?_⟩
  · exact le_trans hc1s ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcs, hca⟩, hcz, hc8⟩, hcE, hcn⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (8 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  obtain ⟨hk2, hkc, hxi, hxr, hu1, hτ, hε, hτl⟩ := hsite c hcs k h2k hkN
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hn0 : ¬ k ≤ P.n0 := by
    intro h
    have h3 : 3 * ((P.n0 : ℝ) + 1) ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcn; linarith
    have : (k : ℝ) ≤ P.n0 := by exact_mod_cast h
    nlinarith only [hkc, h3, this]
  have hlog1 : 1 ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc0]; linarith
  set zc : ℝ := c ^ (-(1 / 3) : ℝ) with hzc
  have hzc0 : 0 < zc := Real.rpow_pos_of_pos hc0 _
  have hzcε : zc ≤ ε0 := hz c hcz
  have hzc12 : zc ≤ 1 / 2 := hzcε.trans (min_le_left _ _)
  have hzc1 : zc ≤ 1 := by linarith
  have hzcQ : zc ≤ 1 / (8 * Q + 1) := hzcε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hzcT : zc ≤ 1 / (4 * T0 + 1) :=
    hzcε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hzcU : zc ≤ 1 / (4 * U0 * T0 + 1) :=
    hzcε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have e1 : c ^ (-1 : ℝ) = zc ^ 3 := rpow_eq_pow hc0.le _ 3 _ (by norm_num)
  have e2 : c ^ (-(2 / 3) : ℝ) = zc ^ 2 := rpow_eq_pow hc0.le _ 2 _ (by norm_num)
  have e3 : c ^ (-3 : ℝ) = zc ^ 9 := rpow_eq_pow hc0.le _ 9 _ (by norm_num)
  have e4 : c⁻¹ = zc ^ 3 := by rw [← e1, Real.rpow_neg_one]
  set ℓ : ℝ := c ^ (-1 : ℝ) * Real.log c with hℓ
  have hℓ3 : zc ^ 3 ≤ ℓ := by
    rw [hℓ, e1]; nlinarith only [hlog1, pow_pos hzc0 3]
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (pow_pos hzc0 3) hℓ3
  have hℓ2 : ℓ ≤ 3 * zc ^ 2 := by
    have := log_zc_le hc0
    rw [← hzc] at this
    rw [hℓ, e1]
    nlinarith only [this, hzc0]
  have hℓ1 : ℓ ≤ 1 := by
    have : zc ^ 2 ≤ 1 / 4 := by nlinarith only [hzc0, hzc12]
    linarith only [hℓ2, this]
  obtain ⟨⟨hxi', hxW⟩, ⟨hτr0, hτru⟩, hq, hAlo, hAhi⟩ := hf c hca k hk2 hkN
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδ4 := delta_le_quarter P.toCutoffParams hc8
  obtain ⟨hR0, hR2, -⟩ := Rdel_facts hxi hδ0 hδ4
  set x := chiTildeOf D.toOuterTipDatum P.toCutoffParams c k with hxdef
  set R := Rdel (delta P.toCutoffParams c) x with hRdef
  set A : ℝ := 2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c (aOfX x) * |airyZero k| with hA
  set zk : ℝ := (k : ℝ) ^ (1 / 3 : ℝ) with hzk
  have hzk0 : 0 < zk := Real.rpow_pos_of_pos hk0 _
  set g : ℝ := zc * zk with hg
  have hg0 : 0 < g := mul_pos hzc0 hzk0
  have hg3 : g ^ 3 = zc ^ 3 * (k : ℝ) := by
    have : zk ^ 3 = k := by
      rw [← rpow_eq_pow hk0.le (1 / 3 : ℝ) 3 1 (by norm_num), Real.rpow_one]
    rw [hg, mul_pow, this]
  have hkc' : (k : ℝ) ≤ c := by
    have := (Nat.cast_le (α := ℝ)).mpr hkN
    have h2 : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    have h3 : P.ν0 * c ≤ c := by have := P.ν0_lt_one; nlinarith only [this, hc0]
    linarith only [this, h2, h3]
  have hg1 : g ≤ 1 := by
    have h4 : zc ^ 3 * c = 1 := by rw [← e4, inv_mul_cancel₀ hc0.ne']
    have h5 : g ^ 3 ≤ 1 := by rw [hg3]; nlinarith only [hkc', h4, pow_pos hzc0 3]
    by_contra h6; push Not at h6
    have : 1 < g ^ 3 := one_lt_pow₀ h6 (by norm_num)
    linarith
  set g0 : ℝ := (P.ν0 / 3) ^ (1 / 3 : ℝ) with hg0def
  have hg00 : 0 < g0 := Real.rpow_pos_of_pos (by positivity) _
  have hg03 : g0 ^ 3 = P.ν0 / 3 := by
    rw [hg0def, ← rpow_eq_pow (by positivity) (1 / 3 : ℝ) 3 1 (by norm_num), Real.rpow_one]
  have hgg0 : g0 ≤ g := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hg0.le ?_
    rw [hg03, hg3]
    have h4 : zc ^ 3 * c = 1 := by rw [← e4, inv_mul_cancel₀ hc0.ne']
    have h5 := mul_le_mul_of_nonneg_left hkc (pow_pos hzc0 3).le
    have h6 : zc ^ 3 * (P.ν0 / 3 * c) = P.ν0 / 3 * (zc ^ 3 * c) := by ring
    rw [h6, h4, mul_one] at h5
    exact h5
  have hAlo' : 3 * Real.log c ≤ A := by
    have h1 : B3 * (P.Kδ * Real.log c) * g ^ 2 ≤ A := hAlo
    have h2 : 3 ≤ B3 * P.Kδ * g0 ^ 2 := by
      have h5 : 3 / (B3 * g0 ^ 2) ≤ P.Kδ := hKP
      rw [div_le_iff₀ (by positivity)] at h5; linarith only [h5]
    have h3 : g0 ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ hg00.le hgg0 2
    have h4 : 3 ≤ B3 * P.Kδ * g ^ 2 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have hl0 : 0 ≤ Real.log c := Real.log_nonneg hc1'.le
    nlinarith only [h1, h4, hl0]
  have hex : Real.exp (-A) ≤ zc ^ 9 := by
    calc Real.exp (-A) ≤ Real.exp (Real.log c * (-3)) := Real.exp_le_exp.mpr (by linarith only [hAlo'])
      _ = c ^ (-3 : ℝ) := by rw [Real.rpow_def_of_pos hc0]
      _ = zc ^ 9 := e3
  have hex0 : 0 < Real.exp (-A) := Real.exp_pos _
  set Θ : ℝ := 1 - Real.exp (-A) with hΘ
  have hθ' : Q * zc ^ 9 ≤ ℓ := by
    have h1 : Q * zc ≤ 1 / 8 := by
      have : zc * (8 * Q + 1) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hzcQ; linarith only [hzcQ]
      nlinarith only [this, hzc0, hQ]
    have h2 : zc ^ 6 ≤ zc := by
      have : zc ^ 6 = zc * zc ^ 5 := by ring
      have h5 : zc ^ 5 ≤ 1 := pow_le_one₀ hzc0.le hzc1
      rw [this]; nlinarith only [h5, hzc0]
    have : Q * zc ^ 9 = zc ^ 3 * (Q * zc ^ 6) := by ring
    rw [this]
    have h3 : Q * zc ^ 6 ≤ Q * zc := mul_le_mul_of_nonneg_left h2 hQ.le
    nlinarith only [h1, h3, hℓ3, pow_pos hzc0 3]
  have hq' : |qSubOf D P.toCutoffParams c x| ≤ Q * zc ^ 9 * R := by
    refine hq.trans ?_
    have h1 : g ^ 2 ≤ 1 := by nlinarith only [hg1, hg0]
    have h2 : Q * g ^ 2 * Real.exp (-A) ≤ Q * 1 * zc ^ 9 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left h1 hQ.le) hex hex0.le (by positivity)
      linarith only [this]
    have := mul_le_mul_of_nonneg_right h2 hR0.le
    simpa using this
  -- the factor Υ
  have ha1 : 0 < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
  have hlt := UpperE1.abs_airyZero_lt hk2
  have hak : 0 < |airyZero k| := lt_trans ha1 hlt
  set u : ℝ := |airyZero 1| / |airyZero k| with hudef
  have hu0 : 0 < u := by positivity
  have hu1' : u < 1 := by rw [hudef, div_lt_one hak]; exact hlt
  set ε : ℝ := epsTip c x with hεdef
  have hε0' : 0 ≤ ε := epsTip_nonneg hxi hc0
  have huU : u ≤ U0 * zc ^ 2 := by rw [← e2]; exact hu1
  have hzc3 : zc ^ 3 ≤ zc := by
    have : zc ^ 3 = zc * zc ^ 2 := by ring
    have h5 : zc ^ 2 ≤ 1 := pow_le_one₀ hzc0.le hzc1
    rw [this]; nlinarith only [h5, hzc0]
  have ht0 : 0 ≤ T0 * zc ^ 3 := by positivity
  have ht4 : T0 * zc ^ 3 ≤ 1 / 4 := by
    have h1 : T0 * zc ≤ 1 / 4 := by
      have : zc * (4 * T0 + 1) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hzcT; linarith only [hzcT]
      nlinarith only [this, hzc0, hT0]
    nlinarith only [mul_le_mul_of_nonneg_left hzc3 hT0.le, h1]
  have hut : u * (T0 * zc ^ 3) ≤ 1 / 4 := by nlinarith only [hu1', ht4, ht0, hu0]
  have hτ' : lam c * (|airyZero k| / kappaComb) * (1 - T0 * zc ^ 3) ≤ langerTau x := by
    rw [← e4]; exact hτl
  have hΥ := upsilon_upper hc0 hxi hk2 ht0 (by linarith only [ht4]) hτ' hut
  have hΥ0 : 0 ≤ Upsilon c x k := by
    unfold Upsilon
    exact mul_nonneg (by rw [sub_nonneg, div_le_one hak]; exact hlt.le) (Real.exp_pos _).le
  have hηℓ : 4 * (u * (T0 * zc ^ 3)) ≤ ℓ := by
    have h1 : u * (T0 * zc ^ 3) ≤ U0 * zc ^ 2 * (T0 * zc ^ 3) := mul_le_mul_of_nonneg_right huU ht0
    have e : 4 * (U0 * zc ^ 2 * (T0 * zc ^ 3)) = (4 * U0 * T0 * zc) * zc ^ 4 := by ring
    have h2 : 4 * U0 * T0 * zc ≤ 1 := by
      have : zc * (4 * U0 * T0 + 1) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hzcU; linarith only [hzcU]
      nlinarith only [this, hzc0, hU0, hT0, mul_pos hU0 hT0]
    have h4 : zc ^ 4 ≤ zc ^ 3 := by
      have : zc ^ 4 = zc * zc ^ 3 := by ring
      have h5 : zc ^ 3 ≤ 1 := pow_le_one₀ hzc0.le hzc1
      rw [this]; nlinarith only [h5, pow_pos hzc0 3, hzc1]
    have h5 : (4 * U0 * T0 * zc) * zc ^ 4 ≤ 1 * zc ^ 4 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith only [h1, e, h5, h4, hℓ3]
  have hη0 : 0 ≤ 4 * (u * (T0 * zc ^ 3)) := by positivity
  -- assemble
  have hfin := height_alg_up (R := R) (Υ := Upsilon c x k) (ε := ε) (η := 4 * (u * (T0 * zc ^ 3))) (Θ := Θ)
    (q := qSubOf D P.toCutoffParams c x) (CI := 0) (ℓ := ℓ) (θ' := Q * zc ^ 9) (S1 := 0) (S2 := 0) (A1 := 0) (A2 := 0)
    hR0.le (hR2.trans (by
      have : (√2 : ℝ) < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      exact this.le)) le_rfl hℓ0.le hℓ1 hε0' hΥ hΥ0 hη0 hηℓ (by rw [hΘ]; linarith only [hex0]) hq' hθ' (by positivity)
    (by simp) le_rfl (by simp) le_rfl le_rfl
  simp only [zero_mul, mul_zero, add_zero, mul_zero] at hfin
  exact ⟨hxi, by nlinarith only [hfin]⟩


set_option maxHeartbeats 1600000 in
/-- **The buffer-free mid height** (Virasoro instance of `mid0Of`): `mid0_le_II` keeps its statement. -/
theorem mid0_le_II :
    ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
      ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
        Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
        Upsilon c (chiTilde P.toCutoffParams c (k : ℝ)) k *
            (Rdel (delta P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) *
                (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
                  (aOfX (chiTilde P.toCutoffParams c (k : ℝ))) * |airyZero k|))) -
              qSub P.toCutoffParams c (chiTilde P.toCutoffParams c (k : ℝ))) -
          Rdel (delta P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) /
            (1 + epsTip c (chiTilde P.toCutoffParams c (k : ℝ))) ≤ 6 * (c ^ (-1 : ℝ) * Real.log c) := by
  obtain ⟨νs, hνs, Km, h⟩ := mid0Of virasoroUpperDatum
  refine ⟨νs, hνs, Km, fun P hν hK => ?_⟩
  obtain ⟨C, c1, hC, hc1, hc⟩ := h P hν hK
  refine ⟨C, c1, hC, hc1, fun c hcc k h2k hkN => ?_⟩
  obtain ⟨hxi, hin⟩ := hc c hcc k h2k hkN
  have hc0 : 0 < c := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hsh : xiStar ≤ chiSh P.toCutoffParams c (k : ℝ) :=
    (chiSh_spec_half P.toCutoffParams hc0 (by linarith)).1.le
  have hct := chiTildeOf_virasoro P.toCutoffParams c (k : ℝ) hsh
  rw [virasoroUpperDatum_toOuterTipDatum, hct] at hxi hin
  rw [qSubOf_virasoro P.toCutoffParams c hxi.le] at hin
  exact hin

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.mid0_le_II' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid0_le_II

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.mid0Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid0Of

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
