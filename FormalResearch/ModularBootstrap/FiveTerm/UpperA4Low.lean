module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Wpt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4AiryCell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperPairTaylor
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Height

/-!
# FIVE-U assembly A4: `E8cellLow`, the ingredients

* `t1_lower` (L2, step 1): for a scale `t` (`ScaleHyp`) whose values at the integers `1 ≤ k ≤ 2N` are the displaced zeros
  `|u_k|` with `|a_k - u_k| ≤ C_d λ k^{-2/3}`, `C_d λ ≤ 1/4`: `e^{-C_0} (n+1)^{-1/3} ≤ t'(n)` (MVT on `[n, n+1]`, the gap bound
  `a_n - a_{n+1} ≥ 1.8 (n+1)^{-1/3}` and `ratio_bounds` for `t'`).
* `eta_low`: for `n ≤ n_0`, `η_n² = C_I² c^{-1/3} δ`.
* `low_pt`: the pointwise lower bound `½ Ai(-v)² pref ε_n²/(v - |a_n|)² ≤ Re W_D^tip(-v)` for `v` in the cell of `a_n`,
  `n ≤ N_split`, off the zeros (comb `≥ 1`, `wtip_pt_factor`, `pt_defect_le`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4Low

open FormalResearch.Special UpperDesign UpperA4Wpt FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- `n^{-2/3} ≤ (n+1)^{-1/3}` for `n ≥ 2`. -/
lemma rpow_two_thirds_le {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ ((n : ℝ) + 1) ^ (-(1 / 3) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (n : ℝ) ^ (-(2 / 3) : ℝ) = ((n : ℝ) ^ 2) ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)

theorem t1_lower {t t1 t2 t3 : ℝ → ℝ} {C0 Cd l : ℝ} (hS : ScaleHyp t t1 t2 t3 C0) {u : ℕ → ℝ} {N n : ℕ}
    (hn : 2 ≤ n) (hnN : n + 1 ≤ 2 * N) (hts : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * N → t k = -u k)
    (hdisp : ∀ k : ℕ, 2 ≤ k → |airyZero k - u k| ≤ Cd * l * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hCl : Cd * l ≤ 1 / 4) :
    Real.exp (-C0) * ((n : ℝ) + 1) ^ (-(1 / 3) : ℝ) ≤ t1 n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < ((n : ℝ) + 1) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  -- MVT
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope t t1 (show (n : ℝ) < n + 1 by linarith)
    (fun x hx => (hS.d0 x (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => hS.d0 x (by linarith [hx.1]))
  have hsl : t1 ξ = t ((n : ℝ) + 1) - t n := by rw [hξe]; ring
  have htn : t (n : ℝ) = -u n := hts n (by omega) (by omega)
  have htn1 : t ((n : ℝ) + 1) = -u (n + 1) := by
    have := hts (n + 1) (by omega) hnN
    push_cast at this; exact this
  have hg := airyZero_gap_bounds hn
  have hd1 := hdisp n hn
  have hd2 := hdisp (n + 1) (by omega)
  have hr1 := rpow_two_thirds_le hn
  have hr2 : ((n + 1 : ℕ) : ℝ) ^ (-(2 / 3) : ℝ) ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by norm_num)
  have hl0 : 0 ≤ Cd * l := by
    have := (abs_nonneg _).trans hd1
    have h2 : 0 < (n : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    by_contra hneg
    push Not at hneg
    nlinarith
  have hbd1 : |airyZero n - u n| ≤ 1 / 4 * ((n : ℝ) + 1) ^ (-(1 / 3) : ℝ) :=
    hd1.trans (by nlinarith [mul_le_mul_of_nonneg_left hr1 hl0])
  have hbd2 : |airyZero (n + 1) - u (n + 1)| ≤ 1 / 4 * ((n : ℝ) + 1) ^ (-(1 / 3) : ℝ) :=
    hd2.trans (by nlinarith [mul_le_mul_of_nonneg_left (hr2.trans hr1) hl0])
  have hgap : (n + 1 : ℝ) ^ (-(1 / 3) : ℝ) ≤ t1 ξ := by
    rw [hsl, htn, htn1]
    have h1 := abs_le.mp hbd1
    have h2 := abs_le.mp hbd2
    nlinarith [hg.1]
  have hξ1 : 1 ≤ ξ := by linarith [hξ.1]
  have hrat := ratio_bounds hS.c0 hS.d1 hS.pos hS.b2 hn2 (ξ := ξ) (by
    rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2])
  have : Real.exp (-C0) * t1 ξ ≤ t1 n := by
    have h := hrat.2
    have e : Real.exp (-C0) * (Real.exp C0 * t1 n) = t1 n := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    calc Real.exp (-C0) * t1 ξ ≤ Real.exp (-C0) * (Real.exp C0 * t1 n) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := e
  calc Real.exp (-C0) * ((n : ℝ) + 1) ^ (-(1 / 3) : ℝ) ≤ Real.exp (-C0) * t1 ξ :=
        mul_le_mul_of_nonneg_left hgap (Real.exp_pos _).le
    _ ≤ _ := this


/-- For `n ≤ n_0`: `η_n² = C_I² c^{-1/3} δ` over `D : UpperDatum` (`etaOf`). -/
lemma eta_lowOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 1 ≤ c) {n : ℕ} (hn : n ≤ P.n0)
    (hCI : 0 ≤ P.CI) :
    etaOf D P c n ^ 2 = P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c := by
  have hpi := Real.pi_pos
  have hc0 : 0 < c := by linarith
  have hδ := UpperE1.delta_nonneg P.toCutoffParams hc
  set y : ℝ := P.CI * c ^ (-(1 / 6) : ℝ) * (delta P.toCutoffParams c) ^ (1 / 2 : ℝ) with hy
  have hy0 : 0 ≤ y := by
    rw [hy]; have := Real.rpow_nonneg hc0.le (-(1 / 6) : ℝ); have := Real.rpow_nonneg hδ (1 / 2 : ℝ); positivity
  have hco : coshm1Of D P c n = Real.cosh (2 * π * y) - 1 := by
    unfold coshm1Of; exact if_pos hn
  have hc1 : 1 ≤ Real.cosh (2 * π * y) := Real.one_le_cosh _
  have hη : etaOf D P c n = y := by
    unfold etaOf etaOfCoshm1
    rw [hco, max_eq_left (by linarith), show 1 + (Real.cosh (2 * π * y) - 1) = Real.cosh (2 * π * y) by ring,
      Real.arcosh_cosh (by positivity)]
    field_simp
  have h1 : (c ^ (-(1 / 6) : ℝ)) ^ 2 = c ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have h2 : ((delta P.toCutoffParams c) ^ (1 / 2 : ℝ)) ^ 2 = delta P.toCutoffParams c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]; norm_num
  rw [hη, hy, mul_pow, mul_pow, h1, h2]

/-- For `n ≤ n_0`: `η_n² = C_I² c^{-1/3} δ` (the Virasoro instance of `eta_lowOf`). -/
lemma eta_low (P : UpperParams) {c : ℝ} (hc : 1 ≤ c) {n : ℕ} (hn : n ≤ P.n0) (hCI : 0 ≤ P.CI) :
    eta P c n ^ 2 = P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c := by
  rw [← OuterStrip.etaOf_virasoro_low P c hn]
  exact eta_lowOf OuterStrip.virasoroUpperDatum P hc hn hCI

/-- A finite product of factors `≥ 1` dominates each factor. -/
lemma single_le_prod_of_one_le {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ k ∈ s, 1 ≤ f k) {n : ℕ} (hn : n ∈ s) :
    f n ≤ ∏ k ∈ s, f k := by
  rw [← Finset.mul_prod_erase s f hn]
  have : 1 ≤ ∏ k ∈ s.erase n, f k := Finset.one_le_prod₀ fun k hk => h k (Finset.mem_of_mem_erase hk)
  have h0 : 0 ≤ f n := zero_le_one.trans (h n hn)
  nlinarith

/-- **Sequence form of `low_pt`** (`cts:Wtip-vac`, Lemma C13 (3) Region I). For window data `(u, ev)` satisfying the
tail hypothesis, with sites `u_k = a_k` for `2 ≤ k ≤ N` and widths `ev_k = 0` beyond `2N`: at `v` in the cell of `a_n`
(`n ≤ N`), off the zeros, `½ Ai(-v)² pref ev_n²/(v - |a_n|)² ≤ Re W(-v)`, with `W = airyWindowProd 1 (a_1 - d) u ev`. -/
theorem low_pt_gen (N : ℕ) {u ev : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u ev) (d : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hnN : n ≤ N) (hu0 : ∀ k : ℕ, 2 ≤ k → k ≤ N → u k = airyZero k) (he : ∀ k : ℕ, 2 * N < k → ev k = 0)
    {v : ℝ} (hv : AiryCell n v) (hne : ∀ k : ℕ, 1 ≤ k → -v ≠ airyZero k) {D : ℝ} (hD : 0 ≤ D)
    (hdisp : ∀ k : ℕ, N < k → |airyZero k - u k| ≤ D * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hS : 4 * (5 * D * (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) + 40 * D ^ 2) ≤ 1 / 4)
    (hpref : 0 ≤ v - |airyZero 1| - d) :
    1 / 2 * (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) *
      (ev n ^ 2 / (v - |airyZero n|) ^ 2)) ≤ (airyWindowProd 1 (airyZero 1 - d) u ev ((-v : ℝ) : ℂ)).re := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hsum, hle⟩ := pt_defect_le (u := u) hD hN1 hn hnN hu0 hdisp hv
  obtain ⟨R, hW, hR, hT0⟩ := wtip_pt_factor_gen u ev hH d hne (L := 2 * N) he hsum hle
  rw [hW]
  have hexp : Real.exp (4 * (5 * D * (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) + 40 * D ^ 2)) - 1 ≤ 1 / 2 := by
    set S := 4 * (5 * D * (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) + 40 * D ^ 2)
    have hS0 : 0 ≤ S := by
      have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have h1 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
      have h2 := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ N) (-(1 / 3) : ℝ)
      positivity
    have := Real.abs_exp_sub_one_le (x := S) (by rw [abs_of_nonneg hS0]; linarith)
    rw [abs_of_nonneg hS0] at this
    have h3 := le_abs_self (Real.exp S - 1)
    linarith
  have hR2 : -(1 / 2 : ℝ) ≤ R := by have := (abs_le.mp hR).1; linarith
  have hcomb : (ev n ^ 2 / (v - |airyZero n|) ^ 2) ≤
      ∏ k ∈ Finset.Icc 2 (2 * N), (1 + ev k ^ 2 / (-v - airyZero k) ^ 2) := by
    have hfac : ∀ k ∈ Finset.Icc 2 (2 * N), 1 ≤ 1 + ev k ^ 2 / (-v - airyZero k) ^ 2 :=
      fun k _ => by
        have : 0 ≤ ev k ^ 2 / (-v - airyZero k) ^ 2 := by positivity
        linarith
    have h1 := single_le_prod_of_one_le hfac (n := n) (Finset.mem_Icc.2 ⟨hn, by omega⟩)
    have e' : (-v - airyZero n) ^ 2 = (v - |airyZero n|) ^ 2 := by
      rw [abs_of_neg (airyZero_neg n)]; ring
    rw [e'] at h1
    have : 0 ≤ ev n ^ 2 / (v - |airyZero n|) ^ 2 := by positivity
    linarith
  set Pr := ∏ k ∈ Finset.Icc 2 (2 * N), (1 + ev k ^ 2 / (-v - airyZero k) ^ 2)
  have hA : 0 ≤ airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) := by positivity
  have hPr0 : 0 ≤ Pr := Finset.prod_nonneg fun k _ => by positivity
  have hTge : 1 / 2 * (ev n ^ 2 / (v - |airyZero n|) ^ 2) ≤ Pr * (1 + R) := by
    have h1 : 1 / 2 * Pr ≤ Pr * (1 + R) := by nlinarith
    have h2 : 1 / 2 * (ev n ^ 2 / (v - |airyZero n|) ^ 2) ≤ 1 / 2 * Pr := by linarith
    linarith
  calc 1 / 2 * (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) *
        (ev n ^ 2 / (v - |airyZero n|) ^ 2))
      = (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2)) *
        (1 / 2 * (ev n ^ 2 / (v - |airyZero n|) ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hTge hA

/-- The Virasoro form of `low_pt_gen` (`Wtip`, `uSite`, `epsU`). -/
theorem low_pt (P : UpperParams) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ Nsplit P.toCutoffParams c) {v : ℝ}
    (hv : AiryCell n v) (hne : ∀ k : ℕ, 1 ≤ k → -v ≠ airyZero k) {D : ℝ} (hD : 0 ≤ D)
    (hdisp : ∀ k : ℕ, Nsplit P.toCutoffParams c < k →
      |airyZero k - uSite P.toCutoffParams c k| ≤ D * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hS : 4 * (5 * D * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
      (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) + 40 * D ^ 2) ≤ 1 / 4)
    (hpref : 0 ≤ v - |airyZero 1| - d) :
    1 / 2 * (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) *
      (epsU P c n ^ 2 / (v - |airyZero n|) ^ 2)) ≤ (Wtip P c d ((-v : ℝ) : ℂ)).re :=
  low_pt_gen _ (UpperE8.wtip_tail_hyp P c) d hn hnN (fun k _ hk => by unfold uSite; exact if_pos hk)
    (fun k hk => by unfold epsU; rw [if_neg]; omega) hv hne hD hdisp hS hpref

/-- **`low_pt` over `D : UpperDatum`** (`WtipOf D`, `uSiteOf D`, `epsUOf D`). -/
theorem low_ptOf (D : UpperDatum) (P : UpperParams) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hnN : n ≤ Nsplit P.toCutoffParams c) {v : ℝ}
    (hv : AiryCell n v) (hne : ∀ k : ℕ, 1 ≤ k → -v ≠ airyZero k) {Dl : ℝ} (hD : 0 ≤ Dl)
    (hdisp : ∀ k : ℕ, Nsplit P.toCutoffParams c < k →
      |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Dl * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hS : 4 * (5 * Dl * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
      (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) + 40 * Dl ^ 2) ≤ 1 / 4)
    (hpref : 0 ≤ v - |airyZero 1| - d) :
    1 / 2 * (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) *
      (UpperE8.epsUOf D P c n ^ 2 / (v - |airyZero n|) ^ 2)) ≤ (UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)).re :=
  low_pt_gen _ (UpperE8.wtip_tail_hypOf D P c) d hn hnN (fun k _ hk => by unfold UpperE8.uSiteOf; exact if_pos hk)
    (fun k hk => by unfold UpperE8.epsUOf; rw [if_neg]; omega) hv hne hD hdisp hS hpref

/-- `|a_{n+1}| ≤ 4 n^{2/3}` for `n ≥ 2`. -/
lemma abs_zero_succ_le {n : ℕ} (hn : 2 ≤ n) : -airyZero (n + 1) ≤ 4 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set r : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0 _
  have hr3 : r ^ 3 = n := by rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
  have h := (airyZero_abs_cube_bounds (n := n + 1) (by omega)).2
  push_cast at h
  have : (4 * r ^ 2) ^ 3 = 64 * (n : ℝ) ^ 2 := by rw [← hr3]; ring
  rw [this]; nlinarith

/-- A real in the cell of `a_n`, not equal to `|a_n|`, is not `|a_k|` for any `k ≥ 1`. -/
lemma cell_ne_zero {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : AiryCell n v) (hne : v ≠ |airyZero n|) :
    ∀ k : ℕ, 1 ≤ k → -v ≠ airyZero k := by
  intro k hk h
  have hvk : v = |airyZero k| := by rw [abs_of_neg (airyZero_neg k)]; linarith
  have hmono : ∀ i j : ℕ, 1 ≤ i → i < j → |airyZero i| < |airyZero j| := fun i j hi hij => by
    have := airyZero_lt_of_lt hi hij
    rw [abs_of_neg (airyZero_neg i), abs_of_neg (airyZero_neg j)]; linarith
  have hmono' : ∀ i j : ℕ, 1 ≤ i → i ≤ j → |airyZero i| ≤ |airyZero j| := fun i j hi hij => by
    rcases hij.eq_or_lt with h | h
    · rw [h]
    · exact (hmono i j hi h).le
  obtain ⟨h1, h2⟩ := hv
  rcases lt_trichotomy k n with hlt | heq | hgt
  · have := hmono' k (n - 1) hk (by omega)
    have h3 := hmono (n - 1) n (by omega) (by omega)
    linarith
  · exact hne (heq ▸ hvk)
  · have := hmono' (n + 1) k (by omega) (by omega)
    have h3 := hmono n (n + 1) (by omega) (by omega)
    linarith

/-- **The floor off the node, sequence form** (`cts:Wtip-vac`, Lemma C13 (3) Region I): for window data `(u, ev)`
with the tail hypothesis and the cut `N`, `η_n ≥ 0` with `c_L η_n n^{-1/3} ≤ ev_n`, and the cell lower bound
`Ai(-v)² ≥ c_A n^{1/3}(v - |a_n|)²`: `c_A c_L² /16 · η_n²/n ≤ Re W(-v)` for `v` in the cell of `a_n`, `v ≠ |a_n|`. -/
theorem low_floor_off_gen (N : ℕ) {u ev : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u ev) (d : ℝ) {ηn : ℝ}
    (hη0 : 0 ≤ ηn) {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N)
    (hu0 : ∀ k : ℕ, 2 ≤ k → k ≤ N → u k = airyZero k) (he : ∀ k : ℕ, 2 * N < k → ev k = 0)
    {cA cL : ℝ} (hcA : 0 < cA) (hcL : 0 < cL)
    (hL1 : ∀ v : ℝ, AiryCell n v → cA * (n : ℝ) ^ (1 / 3 : ℝ) * (v - |airyZero n|) ^ 2 ≤ airyAi (-v) ^ 2)
    (hε : cL * ηn / (n : ℝ) ^ (1 / 3 : ℝ) ≤ ev n)
    (hd : |d| ≤ (|airyZero 2| - |airyZero 1|) / 4) {D : ℝ} (hD : 0 ≤ D)
    (hdisp : ∀ k : ℕ, N < k → |airyZero k - u k| ≤ D * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hS : 4 * (5 * D * (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) + 40 * D ^ 2) ≤ 1 / 4)
    {v : ℝ} (hv : AiryCell n v) (hne : v ≠ |airyZero n|) :
    cA * cL ^ 2 / 16 * (ηn ^ 2 / n) ≤ (airyWindowProd 1 (airyZero 1 - d) u ev ((-v : ℝ) : ℂ)).re := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set r : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0 _
  have hr3 : r ^ 3 = n := by rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hz1 : |airyZero 1| = -airyZero 1 := abs_of_neg (airyZero_neg 1)
  have hz2 : |airyZero 2| = -airyZero 2 := abs_of_neg (airyZero_neg 2)
  have hzn : |airyZero n| = -airyZero n := abs_of_neg (airyZero_neg n)
  have hzm : |airyZero (n - 1)| = -airyZero (n - 1) := abs_of_neg (airyZero_neg (n - 1))
  have hz12 : |airyZero 1| < |airyZero 2| := by
    have := airyZero_strictAnti (n := 1) le_rfl
    rw [hz1, hz2]; linarith
  -- position bounds
  have hv_low : (|airyZero 1| + |airyZero 2|) / 2 ≤ v := by
    obtain ⟨h1, -⟩ := hv
    have a1 : airyZero (n - 1) ≤ airyZero 1 := airyZero_anti le_rfl (by omega)
    have a2 : airyZero n ≤ airyZero 2 := airyZero_anti (by omega) hn
    rw [hzn, hzm] at h1; rw [hz1, hz2]; linarith
  have hv_up : v ≤ 4 * r ^ 2 := by
    obtain ⟨-, h2⟩ := hv
    have a := abs_zero_succ_le hn
    have a' : -airyZero n ≤ -airyZero (n + 1) := by
      have := airyZero_strictAnti (n := n) (by omega); linarith
    rw [hzn, abs_of_neg (airyZero_neg (n + 1))] at h2
    linarith
  set g12 := (|airyZero 2| - |airyZero 1|) / 2 with hg12
  have hg0 : 0 < g12 := by rw [hg12]; linarith
  have hvg : g12 ≤ v - |airyZero 1| := by rw [hg12]; linarith
  have hy0 : 0 < v - |airyZero 1| := lt_of_lt_of_le hg0 hvg
  have hdd : |d| ≤ g12 / 2 := hd.trans (by rw [hg12]; linarith)
  have hxd : (v - |airyZero 1|) / 2 ≤ v - |airyZero 1| - d := by
    have := (abs_le.mp hdd).2
    have hv2 : g12 / 2 ≤ (v - |airyZero 1|) / 2 := by linarith
    linarith
  have hpref0 : 0 ≤ v - |airyZero 1| - d := by linarith
  have hy_le : v - |airyZero 1| ≤ v := by have : 0 ≤ |airyZero 1| := abs_nonneg _; linarith
  have hpref : 1 / (8 * r ^ 2) ≤ (v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 < v := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxd (by positivity : (0:ℝ) ≤ 8 * r ^ 2),
      mul_le_mul_of_nonneg_right hy_le hy0.le]
  have hpt := low_pt_gen N hH d hn hnN hu0 he hv (cell_ne_zero hn hv hne) hD hdisp hS hpref0
  have hδ : 0 < (v - |airyZero n|) ^ 2 := by
    have : v - |airyZero n| ≠ 0 := sub_ne_zero.2 hne
    positivity
  have hAi := hL1 v hv
  set A2 := airyAi (-v) ^ 2 with hA2
  set pf := (v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2 with hpf
  set δ2 := (v - |airyZero n|) ^ 2 with hδ2
  have hq0 : 0 ≤ cL * ηn / r := by positivity
  have hε2 : (cL * ηn / r) ^ 2 ≤ ev n ^ 2 := pow_le_pow_left₀ hq0 hε 2
  have hpf0 : 0 ≤ pf := le_trans (by positivity) hpref
  have h1 : cA * r * δ2 * pf ≤ A2 * pf := mul_le_mul_of_nonneg_right hAi hpf0
  have h2 : 1 / (8 * r ^ 2) * (cA * r * δ2) ≤ pf * (cA * r * δ2) :=
    mul_le_mul_of_nonneg_right hpref (by positivity)
  have key : cA * r * δ2 * (1 / (8 * r ^ 2)) * ((cL * ηn / r) ^ 2 / δ2) ≤
      A2 * pf * (ev n ^ 2 / δ2) := by
    have h3 : cA * r * δ2 * (1 / (8 * r ^ 2)) ≤ A2 * pf := by nlinarith
    have h4 : (cL * ηn / r) ^ 2 / δ2 ≤ ev n ^ 2 / δ2 := div_le_div_of_nonneg_right hε2 hδ.le
    have h5 : 0 ≤ (cL * ηn / r) ^ 2 / δ2 := by positivity
    have h6 : 0 ≤ cA * r * δ2 * (1 / (8 * r ^ 2)) := by positivity
    exact mul_le_mul h3 h4 h5 (le_trans h6 h3)
  have eqK : cA * r * δ2 * (1 / (8 * r ^ 2)) * ((cL * ηn / r) ^ 2 / δ2) =
      (cA * cL ^ 2 / 16 * (ηn ^ 2 / n)) * 2 := by
    rw [← hr3]; field_simp; ring
  rw [eqK] at key
  linarith

/-- The Virasoro form of `low_floor_off_gen` (`eta`, `epsU`, `Wtip`, `uSite`). -/
theorem low_floor_off (P : UpperParams) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ Nsplit P.toCutoffParams c)
    {cA cL : ℝ} (hcA : 0 < cA) (hcL : 0 < cL)
    (hL1 : ∀ v : ℝ, AiryCell n v → cA * (n : ℝ) ^ (1 / 3 : ℝ) * (v - |airyZero n|) ^ 2 ≤ airyAi (-v) ^ 2)
    (hε : cL * eta P c n / (n : ℝ) ^ (1 / 3 : ℝ) ≤ epsU P c n)
    (hd : |d| ≤ (|airyZero 2| - |airyZero 1|) / 4) {D : ℝ} (hD : 0 ≤ D)
    (hdisp : ∀ k : ℕ, Nsplit P.toCutoffParams c < k →
      |airyZero k - uSite P.toCutoffParams c k| ≤ D * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hS : 4 * (5 * D * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
      (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) + 40 * D ^ 2) ≤ 1 / 4)
    {v : ℝ} (hv : AiryCell n v) (hne : v ≠ |airyZero n|) :
    cA * cL ^ 2 / 16 * (eta P c n ^ 2 / n) ≤ (Wtip P c d ((-v : ℝ) : ℂ)).re :=
  low_floor_off_gen _ (UpperE8.wtip_tail_hyp P c) d (ηn := eta P c n) (UpperE1.etaOfCoshm1_nonneg _) hn hnN
    (fun k _ hk => by unfold uSite; exact if_pos hk) (fun k hk => by unfold epsU; rw [if_neg]; omega)
    hcA hcL hL1 hε hd hD hdisp hS hv hne

/-- **The floor off the node over `D : UpperDatum`** (`etaOf`, `epsUOf`, `WtipOf`). -/
theorem low_floor_offOf (D : UpperDatum) (P : UpperParams) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hnN : n ≤ Nsplit P.toCutoffParams c)
    {cA cL : ℝ} (hcA : 0 < cA) (hcL : 0 < cL)
    (hL1 : ∀ v : ℝ, AiryCell n v → cA * (n : ℝ) ^ (1 / 3 : ℝ) * (v - |airyZero n|) ^ 2 ≤ airyAi (-v) ^ 2)
    (hε : cL * etaOf D P c n / (n : ℝ) ^ (1 / 3 : ℝ) ≤ UpperE8.epsUOf D P c n)
    (hd : |d| ≤ (|airyZero 2| - |airyZero 1|) / 4) {Dl : ℝ} (hD : 0 ≤ Dl)
    (hdisp : ∀ k : ℕ, Nsplit P.toCutoffParams c < k →
      |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Dl * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hS : 4 * (5 * Dl * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
      (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) + 40 * Dl ^ 2) ≤ 1 / 4)
    {v : ℝ} (hv : AiryCell n v) (hne : v ≠ |airyZero n|) :
    cA * cL ^ 2 / 16 * (etaOf D P c n ^ 2 / n) ≤ (UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)).re :=
  low_floor_off_gen _ (UpperE8.wtip_tail_hypOf D P c) d (ηn := etaOf D P c n) (UpperE1.etaOfCoshm1_nonneg _) hn hnN
    (fun k _ hk => by unfold UpperE8.uSiteOf; exact if_pos hk)
    (fun k hk => by unfold UpperE8.epsUOf; rw [if_neg]; omega)
    hcA hcL hL1 hε hd hD hdisp hS hv hne

/-- **Continuity of `v ↦ Re W(-v)`**, sequence form (`airyWindowProd` is holomorphic under the tail hypothesis). -/
lemma wtip_re_continuous_gen {u ev : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u ev) (d : ℝ) :
    Continuous fun v : ℝ => (airyWindowProd 1 (airyZero 1 - d) u ev ((-v : ℝ) : ℂ)).re := by
  have hW : Differentiable ℂ (airyWindowProd 1 (airyZero 1 - d) u ev) :=
    FormalResearch.ModularBootstrap.Upper.Window.airyWindowProd_differentiable 1 le_rfl (airyZero 1 - d) _ _ hH
  exact Complex.continuous_re.comp (hW.continuous.comp (Complex.continuous_ofReal.comp continuous_neg))

/-- `v ↦ Re W_D^tip(-v)` is continuous (the Virasoro instance of `wtip_re_continuous_gen`). -/
lemma wtip_re_continuous (P : UpperParams) (c d : ℝ) : Continuous fun v : ℝ => (Wtip P c d ((-v : ℝ) : ℂ)).re :=
  wtip_re_continuous_gen (UpperE8.wtip_tail_hyp P c) d

/-- `v ↦ Re W_D^tip(-v)` over `D : UpperDatum` is continuous. -/
lemma wtip_re_continuousOf (D : UpperDatum) (P : UpperParams) (c d : ℝ) :
    Continuous fun v : ℝ => (UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)).re :=
  wtip_re_continuous_gen (UpperE8.wtip_tail_hypOf D P c) d

/-- **The floor on the whole cell, sequence form** (the node `v = |a_n|` by continuity). -/
theorem low_floor_gen (N : ℕ) {u ev : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u ev) (d : ℝ) {ηn : ℝ}
    (hη0 : 0 ≤ ηn) {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N)
    (hu0 : ∀ k : ℕ, 2 ≤ k → k ≤ N → u k = airyZero k) (he : ∀ k : ℕ, 2 * N < k → ev k = 0)
    {cA cL : ℝ} (hcA : 0 < cA) (hcL : 0 < cL)
    (hL1 : ∀ v : ℝ, AiryCell n v → cA * (n : ℝ) ^ (1 / 3 : ℝ) * (v - |airyZero n|) ^ 2 ≤ airyAi (-v) ^ 2)
    (hε : cL * ηn / (n : ℝ) ^ (1 / 3 : ℝ) ≤ ev n)
    (hd : |d| ≤ (|airyZero 2| - |airyZero 1|) / 4) {D : ℝ} (hD : 0 ≤ D)
    (hdisp : ∀ k : ℕ, N < k → |airyZero k - u k| ≤ D * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hS : 4 * (5 * D * (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) + 40 * D ^ 2) ≤ 1 / 4)
    {v : ℝ} (hv : AiryCell n v) :
    cA * cL ^ 2 / 16 * (ηn ^ 2 / n) ≤ (airyWindowProd 1 (airyZero 1 - d) u ev ((-v : ℝ) : ℂ)).re := by
  by_cases hne : v = |airyZero n|
  · subst hne
    set z := |airyZero n| with hz
    have hzn : z = -airyZero n := abs_of_neg (airyZero_neg n)
    have hzz : z < |airyZero (n + 1)| := by
      rw [hz, abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg (n + 1))]
      have := airyZero_strictAnti (n := n) (by omega); linarith
    set g := (|airyZero (n + 1)| - z) / 2 with hg
    have hg0 : 0 < g := by rw [hg]; linarith
    have hev : ∀ᶠ w in nhdsWithin z (Ioi z), cA * cL ^ 2 / 16 * (ηn ^ 2 / n) ≤
        (airyWindowProd 1 (airyZero 1 - d) u ev ((-w : ℝ) : ℂ)).re := by
      filter_upwards [Ioo_mem_nhdsGT (show z < z + g by linarith)] with w hw
      refine low_floor_off_gen N hH d hη0 hn hnN hu0 he hcA hcL hL1 hε hd hD hdisp hS ?_ hw.1.ne'
      refine ⟨?_, ?_⟩
      · have h1 : |airyZero (n - 1)| ≤ z := by
          rw [hz, abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg (n - 1))]
          have := airyZero_anti (m := n - 1) (n := n) (by omega) (by omega); linarith
        linarith [hw.1]
      · show w ≤ (|airyZero n| + |airyZero (n + 1)|) / 2
        have := hw.2; rw [hg] at this; rw [← hz]; linarith
    exact ge_of_tendsto ((wtip_re_continuous_gen hH d).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  · exact low_floor_off_gen N hH d hη0 hn hnN hu0 he hcA hcL hL1 hε hd hD hdisp hS hv hne

/-- The Virasoro form of `low_floor_gen` (`eta`, `epsU`, `Wtip`, `uSite`). -/
theorem low_floor (P : UpperParams) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ Nsplit P.toCutoffParams c)
    {cA cL : ℝ} (hcA : 0 < cA) (hcL : 0 < cL)
    (hL1 : ∀ v : ℝ, AiryCell n v → cA * (n : ℝ) ^ (1 / 3 : ℝ) * (v - |airyZero n|) ^ 2 ≤ airyAi (-v) ^ 2)
    (hε : cL * eta P c n / (n : ℝ) ^ (1 / 3 : ℝ) ≤ epsU P c n)
    (hd : |d| ≤ (|airyZero 2| - |airyZero 1|) / 4) {D : ℝ} (hD : 0 ≤ D)
    (hdisp : ∀ k : ℕ, Nsplit P.toCutoffParams c < k →
      |airyZero k - uSite P.toCutoffParams c k| ≤ D * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hS : 4 * (5 * D * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
      (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) + 40 * D ^ 2) ≤ 1 / 4)
    {v : ℝ} (hv : AiryCell n v) :
    cA * cL ^ 2 / 16 * (eta P c n ^ 2 / n) ≤ (Wtip P c d ((-v : ℝ) : ℂ)).re :=
  low_floor_gen _ (UpperE8.wtip_tail_hyp P c) d (ηn := eta P c n) (UpperE1.etaOfCoshm1_nonneg _) hn hnN
    (fun k _ hk => by unfold uSite; exact if_pos hk) (fun k hk => by unfold epsU; rw [if_neg]; omega)
    hcA hcL hL1 hε hd hD hdisp hS hv

/-- **The floor on the whole cell over `D : UpperDatum`** (`etaOf`, `epsUOf`, `WtipOf`). -/
theorem low_floorOf (D : UpperDatum) (P : UpperParams) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hnN : n ≤ Nsplit P.toCutoffParams c)
    {cA cL : ℝ} (hcA : 0 < cA) (hcL : 0 < cL)
    (hL1 : ∀ v : ℝ, AiryCell n v → cA * (n : ℝ) ^ (1 / 3 : ℝ) * (v - |airyZero n|) ^ 2 ≤ airyAi (-v) ^ 2)
    (hε : cL * etaOf D P c n / (n : ℝ) ^ (1 / 3 : ℝ) ≤ UpperE8.epsUOf D P c n)
    (hd : |d| ≤ (|airyZero 2| - |airyZero 1|) / 4) {Dl : ℝ} (hD : 0 ≤ Dl)
    (hdisp : ∀ k : ℕ, Nsplit P.toCutoffParams c < k →
      |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Dl * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hS : 4 * (5 * Dl * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
      (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) + 40 * Dl ^ 2) ≤ 1 / 4)
    {v : ℝ} (hv : AiryCell n v) :
    cA * cL ^ 2 / 16 * (etaOf D P c n ^ 2 / n) ≤ (UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)).re :=
  low_floor_gen _ (UpperE8.wtip_tail_hypOf D P c) d (ηn := etaOf D P c n) (UpperE1.etaOfCoshm1_nonneg _) hn hnN
    (fun k _ hk => by unfold UpperE8.uSiteOf; exact if_pos hk)
    (fun k hk => by unfold UpperE8.epsUOf; rw [if_neg]; omega)
    hcA hcL hL1 hε hd hD hdisp hS hv

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Low.low_floorOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms low_floorOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Low.low_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms low_floor

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Low.t1_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1_lower


/-- `1/(2 n^{1/3}) ≤ (n+1)^{-1/3}` for `n ≥ 1`. -/
lemma succ_rpow_ge {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (n : ℝ) ^ (1 / 3 : ℝ)) ≤ ((n : ℝ) + 1) ^ (-(1 / 3) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set r : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0 _
  have hr3 : r ^ 3 = n := by rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hn10 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  set s : ℝ := ((n : ℝ) + 1) ^ (1 / 3 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hn10 _
  have hs3 : s ^ 3 = (n : ℝ) + 1 := by rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hn10.le]; norm_num
  have hsr : s ≤ 2 * r := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
    rw [hs3, mul_pow, hr3]; nlinarith
  rw [Real.rpow_neg hn10.le, one_div]
  have : ((n : ℝ) + 1) ^ (1 / 3 : ℝ) = s := rfl
  rw [this]
  exact inv_anti₀ hs0 hsr

/-- Algebra of (L2): `ε = (t1/χ̃') (η ξ)` and `χ̃' ≤ Q ξ` give `t1 η / Q ≤ ε`. -/
lemma eps_lower_alg {ε η t1v dc xj Q : ℝ} (hη : 0 ≤ η) (hε : ε = t1v / dc * (η * xj)) (ht1 : 0 ≤ t1v)
    (hxj : 0 < xj) (hdc : 0 < dc) (hQ : dc ≤ Q * xj) : t1v * η / Q ≤ ε := by
  have hQ0 : 0 < Q := by
    by_contra h
    push Not at h
    nlinarith
  rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ hQ0 hdc]
  have : 0 ≤ t1v * η * xj := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hQ this]

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4Low
