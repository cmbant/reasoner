/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.CtMorseB

/-!
# Taylor coefficients at the saddle: the jets `(D^j (g/X'))(1)` as explicit polynomials

Source: `constant_terms_five.tex`, `fct:warp-asymp` (3), saddle zone (the third-order Morse coefficients `c₁ = 5/6`,
`c₂ = 205/72`, `c₃ = 22715/1296` of `(fct:morse-3)`, `(fct:PQ-id)`).

For the Taylor coefficients `tc f k = f^{(k)}(1)/k!` this file proves the calculus of Cauchy products (`tc_mul`, `tc_deriv`) and
the explicit recursions for the Morse chart: `q = hadQ p`, `s = √q`, `X' = (y-1)s)'`, `1/X'`, `G = g/X'` and `D h = h'/X'`, so that
`(D^j G)(1)` is an explicit polynomial `jetB P γ j` of the Taylor coefficients `P_k` of `p` (`k = 3, ..., j + 2`) and `γ_i` of `g`.

Class: proved (exact rational algebra).
-/

@[expose] public section

open Set Finset Filter Topology
open scoped ContDiff Nat

namespace FormalResearch.SignUncertainty.FctSym

/-- Taylor coefficient at `1`. -/
noncomputable def tc (f : ℝ → ℝ) (k : ℕ) : ℝ := iteratedDeriv k f 1 / (k ! : ℝ)

lemma tc_zero (f : ℝ → ℝ) : tc f 0 = f 1 := by simp [tc]

lemma tc_deriv (f : ℝ → ℝ) (k : ℕ) : tc (deriv f) k = (k + 1) * tc f (k + 1) := by
  unfold tc
  rw [← iteratedDeriv_succ' , Nat.factorial_succ]
  push_cast
  have : (k ! : ℝ) ≠ 0 := by positivity
  field_simp

lemma tc_mul {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 1) (hg : ContDiffAt ℝ ∞ g 1) (k : ℕ) :
    tc (fun y => f y * g y) k = ∑ i ∈ range (k + 1), tc f i * tc g (k - i) := by
  unfold tc
  have h := iteratedDeriv_mul (n := k) (x := (1 : ℝ)) (f := f) (g := g)
    (hf.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top))
  have h' : iteratedDeriv k (fun y => f y * g y) 1 = _ := h
  rw [h', Finset.sum_div]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hik : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  have hc := Nat.choose_mul_factorial_mul_factorial hik
  have hc' : (k.choose i : ℝ) * (i ! : ℝ) * ((k - i)! : ℝ) = (k ! : ℝ) := by exact_mod_cast hc
  have h1 : (i ! : ℝ) ≠ 0 := by positivity
  have h2 : ((k - i)! : ℝ) ≠ 0 := by positivity
  have h3 : (k ! : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← hc']
  ring

/-! ### Series recursions -/

/-- Taylor coefficients of `q`, from those `P` of the phase: `q = -2 p/(y-1)²`. -/
noncomputable def qS (P : ℕ → ℝ) (k : ℕ) : ℝ := -2 * P (k + 2)

/-- Taylor coefficients of the series square root with constant term `1`. -/
noncomputable def sqS (Q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (Q (k + 1) - ∑ i ∈ (range k).attach, sqS Q (i.1 + 1) * sqS Q (k - i.1)) / 2
termination_by k => k
decreasing_by
  all_goals
    have hi := i.2
    simp only [Finset.mem_range] at hi
    omega

/-- Taylor coefficients of the inverse of a series with constant term `1`. -/
noncomputable def invS (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => -∑ i ∈ (range (k + 1)).attach, a (i.1 + 1) * invS a (k - i.1)
termination_by k => k
decreasing_by
  all_goals
    have hi := i.2
    simp only [Finset.mem_range] at hi
    omega

/-- The coefficients of `D h = h'/X'` from those `h` of `h` and `E` of `1/X'`. -/
noncomputable def dS (E h : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range (k + 1), ((i : ℝ) + 1) * h (i + 1) * E (k - i)

/-- Taylor coefficients of `1/X'` and of `G = g/X'` from those of the phase `P` and of the amplitude `γ`. -/
noncomputable def EtS (P : ℕ → ℝ) : ℕ → ℝ := invS (fun k => ((k : ℝ) + 1) * sqS (qS P) k)

noncomputable def GtS (P γ : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range (k + 1), γ i * EtS P (k - i)

/-- **The jets** `(D^j (g/X'))(1)` as explicit functions of the Taylor coefficients of `p` and `g`. -/
noncomputable def jetB (P γ : ℕ → ℝ) (j : ℕ) : ℝ := ((dS (EtS P))^[j] (GtS P γ)) 0

lemma tc_mul_one_sub {f : ℝ → ℝ} (k : ℕ) (hf : ContDiffAt ℝ ∞ f 1) :
    tc (fun y => (y - 1) * f y) (k + 1) = tc f k := by
  have h1 : ContDiffAt ℝ ∞ (fun y : ℝ => y - 1) 1 := (contDiff_id.sub contDiff_const).contDiffAt
  rw [tc_mul h1 hf, Finset.sum_range_succ']
  have ht : ∀ i, tc (fun y : ℝ => y - 1) i = if i = 1 then 1 else 0 := by
    intro i
    unfold tc
    rcases i with _ | _ | i
    · simp
    · simp
    · have : iteratedDeriv (i + 2) (fun y : ℝ => y - 1) = fun _ => 0 := by
        have hd : deriv (fun y : ℝ => y - 1) = fun _ => (1 : ℝ) := by funext z; simp
        rw [iteratedDeriv_succ', hd]; funext z; simp [iteratedDeriv_const]
      simp [this]
  simp only [ht]
  have hz : ∀ i ∈ range (k + 1), (if i + 1 = 1 then (1 : ℝ) else 0) * tc f (k + 1 - (i + 1)) =
      if i = 0 then tc f k else 0 := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; simp
    · simp [h0]
  rw [Finset.sum_congr rfl hz]
  simp

lemma SymW.contDiffAt' {S : Set ℝ} {w : ℝ → ℝ} {K : ℕ → ℝ} {f : ℝ → ℝ} (hf : SymW S w K f) {y : ℝ} (hy : y ∈ S) :
    ContDiffAt ℝ ∞ f y := by
  obtain ⟨U, hU, hSU, hfU⟩ := hf.smooth
  exact hfU.contDiffAt (hU.mem_nhds (hSU hy))

lemma tc_const_mul (f : ℝ → ℝ) (c : ℝ) (k : ℕ) :
    tc (fun y => c * f y) k = c * tc f k := by
  unfold tc
  rw [iteratedDeriv_const_mul_field]; ring

lemma tc_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 1] g) (k : ℕ) : tc f k = tc g k := by
  unfold tc; rw [h.iteratedDeriv_eq]

/-- `tc q = qS (tc p)`. -/
lemma tc_hadQ {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (h0 : p 1 = 0) (h1 : deriv p 1 = 0) (k : ℕ) :
    tc (hadQ p) k = qS (tc p) k := by
  have hq : ContDiffAt ℝ ∞ (hadQ p) 1 := (hadQ_contDiff hp).contDiffAt
  have hl : ContDiffAt ℝ ∞ (fun y : ℝ => y - 1) 1 := (contDiff_id.sub contDiff_const).contDiffAt
  have hq1 : ContDiffAt ℝ ∞ (fun y => (y - 1) * hadQ p y) 1 := hl.mul hq
  have hp_eq : p = fun y => -1 / 2 * ((y - 1) * ((y - 1) * hadQ p y)) := by
    funext y; rw [hadQ_phase hp h0 h1 y]; ring
  have h2 : tc p (k + 2) = -1 / 2 * tc (hadQ p) k := by
    conv_lhs => rw [hp_eq]
    rw [tc_const_mul _ (-1 / 2)]
    congr 1
    rw [show k + 2 = (k + 1) + 1 from rfl, tc_mul_one_sub (k + 1) hq1, tc_mul_one_sub k hq]
  unfold qS; rw [h2]; ring

lemma sqS_succ (Q : ℕ → ℝ) (k : ℕ) :
    sqS Q (k + 1) = (Q (k + 1) - ∑ i ∈ range k, sqS Q (i + 1) * sqS Q (k - i)) / 2 := by
  rw [sqS]
  congr 2
  exact Finset.sum_attach (range k) (fun i => sqS Q (i + 1) * sqS Q (k - i))

lemma invS_succ (a : ℕ → ℝ) (k : ℕ) :
    invS a (k + 1) = -∑ i ∈ range (k + 1), a (i + 1) * invS a (k - i) := by
  rw [invS]
  congr 1
  exact Finset.sum_attach (range (k + 1)) (fun i => a (i + 1) * invS a (k - i))

/-- A smooth function with `s(1) = 1` and prescribed Taylor coefficients of `s²` has the series square root. -/
lemma tc_eq_sqS {s : ℝ → ℝ} {Q : ℕ → ℝ} (hs1 : s 1 = 1) (hQ : ∀ k, tc (fun y => s y * s y) k = Q k)
    (hsm : ContDiffAt ℝ ∞ s 1) : ∀ k, tc s k = sqS Q k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp [tc_zero, hs1, sqS]
    · have h := hQ (k + 1)
      rw [tc_mul hsm hsm, Finset.sum_range_succ', Finset.sum_range_succ] at h
      have h0 : tc s 0 = 1 := by rw [tc_zero, hs1]
      have hmid : ∑ i ∈ range k, tc s (i + 1) * tc s (k + 1 - (i + 1)) =
          ∑ i ∈ range k, sqS Q (i + 1) * sqS Q (k - i) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi' : i < k := Finset.mem_range.mp hi
        rw [show k + 1 - (i + 1) = k - i by omega, ih (i + 1) (by omega), ih (k - i) (by omega)]
      rw [hmid] at h
      rw [sqS_succ]
      simp only [h0, Nat.sub_self, Nat.sub_zero, mul_one, one_mul, Nat.add_sub_cancel] at h
      linarith

lemma tc_const_one (k : ℕ) : tc (fun _ : ℝ => (1 : ℝ)) (k + 1) = 0 := by
  unfold tc; simp [iteratedDeriv_const]

/-- The Taylor coefficients of the inverse of a smooth function with `f(1) = 1`. -/
lemma tc_eq_invS {f E : ℝ → ℝ} (hf1 : f 1 = 1) (hfE : ∀ᶠ y in 𝓝 1, f y * E y = 1)
    (hf : ContDiffAt ℝ ∞ f 1) (hE : ContDiffAt ℝ ∞ E 1) : ∀ k, tc E k = invS (tc f) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · have : E 1 = 1 := by
        have := hfE.self_of_nhds; rw [hf1] at this; linarith
      simp [tc_zero, this, invS]
    · have h := tc_congr (g := fun _ : ℝ => (1 : ℝ)) (hfE.mono fun y hy => hy) (k + 1)
      rw [tc_mul hf hE, tc_const_one, Finset.sum_range_succ'] at h
      have h0 : tc f 0 = 1 := by rw [tc_zero, hf1]
      have hmid : ∑ i ∈ range (k + 1), tc f (i + 1) * tc E (k + 1 - (i + 1)) =
          ∑ i ∈ range (k + 1), tc f (i + 1) * invS (tc f) (k - i) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi' : i < k + 1 := Finset.mem_range.mp hi
        rw [show k + 1 - (i + 1) = k - i by omega, ih (k - i) (by omega)]
      rw [hmid, Nat.sub_zero, h0, one_mul] at h
      rw [invS_succ]
      linarith

lemma win0_mem_nhds : win0 ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)

lemma chartWin_mem_nhds (w : ℝ) (hw : 0 < w) : chartWin w ∈ 𝓝 (1 : ℝ) :=
  Icc_mem_nhds (by linarith) (by linarith)

section Chart

variable {P : ℕ → ℝ} {p : ℝ → ℝ} {m₁ : ℝ} {g : ℝ → ℝ} {Kg : ℕ → ℝ}

/-- `tc (sOf p) = sqS (qS (tc p))`. -/
lemma tc_sOf (hp : ContDiff ℝ ∞ p) (hpS : SymW win0 (fun _ => (1 : ℝ)) P p) (hm₁ : 0 < m₁)
    (hm : ∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁) (h0 : p 1 = 0) (h1 : deriv p 1 = 0)
    (h2 : iteratedDeriv 2 p 1 = -1) (k : ℕ) : tc (sOf p) k = sqS (qS (tc p)) k := by
  obtain ⟨hs, _, _⟩ := chart_symbols hp hpS hm₁ hm
  have h1w : (1 : ℝ) ∈ win0 := ⟨by norm_num, by norm_num⟩
  have hs1 : sOf p 1 = 1 := by unfold sOf; rw [hadQ_one hp, h2]; simp
  refine tc_eq_sqS hs1 (fun j => ?_) (hs.contDiffAt' h1w) k
  have hev : (fun y => sOf p y * sOf p y) =ᶠ[𝓝 1] hadQ p := by
    filter_upwards [win0_mem_nhds] with y hy
    have hq0 : 0 ≤ hadQ p y := (hm₁.le).trans (hadQ_ge hp hm hy)
    simp only [sOf]; exact Real.mul_self_sqrt hq0
  rw [tc_congr hev, tc_hadQ hp h0 h1]

/-- `tc X' k = (k+1) S_k`. -/
lemma tc_deriv_XcOf (hp : ContDiff ℝ ∞ p) (hpS : SymW win0 (fun _ => (1 : ℝ)) P p) (hm₁ : 0 < m₁)
    (hm : ∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁) (h0 : p 1 = 0) (h1 : deriv p 1 = 0)
    (h2 : iteratedDeriv 2 p 1 = -1) (k : ℕ) :
    tc (deriv (XcOf p)) k = ((k : ℝ) + 1) * sqS (qS (tc p)) k := by
  obtain ⟨hs, _, _⟩ := chart_symbols hp hpS hm₁ hm
  have h1w : (1 : ℝ) ∈ win0 := ⟨by norm_num, by norm_num⟩
  rw [tc_deriv]
  have : XcOf p = fun y => (y - 1) * sOf p y := rfl
  rw [this, tc_mul_one_sub k (hs.contDiffAt' h1w), tc_sOf hp hpS hm₁ hm h0 h1 h2]

/-- `tc (1/X') = EtS (tc p)`. -/
lemma tc_inv_deriv_XcOf (hp : ContDiff ℝ ∞ p) (hpS : SymW win0 (fun _ => (1 : ℝ)) P p) (hm₁ : 0 < m₁)
    (hm : ∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁) (h0 : p 1 = 0) (h1 : deriv p 1 = 0)
    (h2 : iteratedDeriv 2 p 1 = -1) (k : ℕ) : tc (fun y => (deriv (XcOf p) y)⁻¹) k = EtS (tc p) k := by
  obtain ⟨_, _, hXp⟩ := chart_symbols hp hpS hm₁ hm
  obtain ⟨_, hXd1⟩ := chart_at_one hp hpS hm₁ hm h2
  have h1w : (1 : ℝ) ∈ win0 := ⟨by norm_num, by norm_num⟩
  have hcd : ContDiffAt ℝ ∞ (deriv (XcOf p)) 1 := hXp.contDiffAt' h1w
  have hcdE : ContDiffAt ℝ ∞ (fun y => (deriv (XcOf p) y)⁻¹) 1 := hcd.inv (by rw [hXd1]; norm_num)
  have hev : ∀ᶠ y in 𝓝 (1 : ℝ), deriv (XcOf p) y * (deriv (XcOf p) y)⁻¹ = 1 := by
    filter_upwards [chartWin_mem_nhds (chartW P m₁) (chartW_pos P m₁)] with y hy
    have := (chart_deriv_bounds hp hpS hm₁ hm h2 hy).1
    exact mul_inv_cancel₀ (by linarith)
  have := tc_eq_invS hXd1 hev hcd hcdE k
  rw [this]
  unfold EtS
  congr 1
  funext j
  exact tc_deriv_XcOf hp hpS hm₁ hm h0 h1 h2 j

/-- **The jets as polynomials.**  `(D^j (g/X'))(1) = jetB (tc p) (tc g) j`. -/
theorem dop_iter_at_one (hp : ContDiff ℝ ∞ p) (hpS : SymW win0 (fun _ => (1 : ℝ)) P p) (hm₁ : 0 < m₁)
    (hm : ∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁) (h0 : p 1 = 0) (h1 : deriv p 1 = 0)
    (h2 : iteratedDeriv 2 p 1 = -1) (hg : SymW win0 (fun _ => (1 : ℝ)) Kg g) (j : ℕ) :
    ((Dop (deriv (XcOf p)))^[j] (fun y => g y / deriv (XcOf p) y)) 1 = jetB (tc p) (tc g) j := by
  obtain ⟨_, _, hXp⟩ := chart_symbols hp hpS hm₁ hm
  have h1w : (1 : ℝ) ∈ win0 := ⟨by norm_num, by norm_num⟩
  have hXp' := hXp.mono_set (chartWin_sub_win0 P m₁)
  have hG := symW_G hp hpS hm₁ hm h2 hg
  have hmX : ∀ y ∈ chartWin (chartW P m₁), (1 / 2 : ℝ) ≤ deriv (XcOf p) y :=
    fun y hy => (chart_deriv_bounds hp hpS hm₁ hm h2 hy).1
  have hB : ∀ y ∈ chartWin (chartW P m₁), y⁻¹ ≤ 4 / 3 := fun y hy => mem_win0_inv_le (chartWin_sub_win0 P m₁ hy)
  have h1c : (1 : ℝ) ∈ chartWin (chartW P m₁) := ⟨by linarith [chartW_pos P m₁], by linarith [chartW_pos P m₁]⟩
  have hHj := fun j => SymW.dop_iterate hG hXp' (by norm_num) hmX hB j
  obtain ⟨_, hXd1⟩ := chart_at_one hp hpS hm₁ hm h2
  have hcd : ContDiffAt ℝ ∞ (deriv (XcOf p)) 1 := hXp.contDiffAt' h1w
  have hcdE : ContDiffAt ℝ ∞ (fun y => (deriv (XcOf p) y)⁻¹) 1 := hcd.inv (by rw [hXd1]; norm_num)
  have hgc : ContDiffAt ℝ ∞ g 1 := hg.contDiffAt' h1w
  have hGt : ∀ k, tc (fun y => g y / deriv (XcOf p) y) k = GtS (tc p) (tc g) k := by
    intro k
    have hfun : (fun y => g y / deriv (XcOf p) y) = fun y => g y * (deriv (XcOf p) y)⁻¹ := by
      funext y; simp [div_eq_mul_inv]
    rw [hfun, tc_mul hgc hcdE]
    unfold GtS
    exact Finset.sum_congr rfl (fun i _ => by rw [tc_inv_deriv_XcOf hp hpS hm₁ hm h0 h1 h2])
  have hit : ∀ j k, tc ((Dop (deriv (XcOf p)))^[j] (fun y => g y / deriv (XcOf p) y)) k =
      ((dS (EtS (tc p)))^[j] (GtS (tc p) (tc g))) k := by
    intro j
    induction j with
    | zero => intro k; simpa using hGt k
    | succ j ih =>
      intro k
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set h := (Dop (deriv (XcOf p)))^[j] (fun y => g y / deriv (XcOf p) y) with hh
      have hdc : ContDiffAt ℝ ∞ (deriv h) 1 := by
        exact (SymW.deriv_of_le ((hHj j)) (fun x hx => hB x hx)).contDiffAt' h1c
      have hfun : Dop (deriv (XcOf p)) h = fun y => deriv h y * (deriv (XcOf p) y)⁻¹ := by
        funext y; simp [Dop, div_eq_mul_inv]
      rw [hfun, tc_mul hdc hcdE]
      change _ = ∑ i ∈ range (k + 1), ((i : ℝ) + 1) *
        ((dS (EtS (tc p)))^[j] (GtS (tc p) (tc g))) (i + 1) * EtS (tc p) (k - i)
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [tc_deriv, tc_inv_deriv_XcOf hp hpS hm₁ hm h0 h1 h2, ← ih (i + 1)]
  have := hit j 0
  rw [tc_zero] at this
  rw [this]
  rfl

end Chart

/-! ### The cubic model -/

/-- Taylor coefficients at `1` of the cubic model phase `-(y-1)²(y+2)/6`. -/
noncomputable def Pm : ℕ → ℝ := fun k => if k = 2 then -1 / 2 else if k = 3 then -1 / 6 else 0

/-- Taylor coefficients at `1` of the model amplitude `y^{-1/2}` (up to order 4). -/
noncomputable def gm : ℕ → ℝ := fun k =>
  if k = 0 then 1 else if k = 1 then -1 / 2 else if k = 2 then 3 / 8 else if k = 3 then -5 / 16 else
    if k = 4 then 35 / 128 else 0

lemma sqS_zero (Q : ℕ → ℝ) : sqS Q 0 = 1 := by rw [sqS]
lemma invS_zero (a : ℕ → ℝ) : invS a 0 = 1 := by rw [invS]

lemma qS_Pm : qS Pm 0 = 1 ∧ qS Pm 1 = 1 / 3 ∧ qS Pm 2 = 0 ∧ qS Pm 3 = 0 ∧ qS Pm 4 = 0 := by
  norm_num [qS, Pm]

lemma sqS_Pm : sqS (qS Pm) 0 = 1 ∧ sqS (qS Pm) 1 = 1 / 6 ∧ sqS (qS Pm) 2 = -1 / 72 ∧ sqS (qS Pm) 3 = 1 / 432 ∧
    sqS (qS Pm) 4 = -5 / 10368 := by
  obtain ⟨q0, q1, q2, q3, q4⟩ := qS_Pm
  have s0 : sqS (qS Pm) 0 = 1 := sqS_zero _
  have s1 : sqS (qS Pm) 1 = 1 / 6 := by
    rw [sqS_succ]; norm_num [q1]
  have s2 : sqS (qS Pm) 2 = -1 / 72 := by
    rw [sqS_succ]; norm_num [Finset.sum_range_succ, q2, s1]
  have s3 : sqS (qS Pm) 3 = 1 / 432 := by
    rw [sqS_succ]; norm_num [Finset.sum_range_succ, q3, s1, s2]
  have s4 : sqS (qS Pm) 4 = -5 / 10368 := by
    rw [sqS_succ]; norm_num [Finset.sum_range_succ, q4, s1, s2, s3]
  exact ⟨s0, s1, s2, s3, s4⟩

lemma EtS_Pm : EtS Pm 0 = 1 ∧ EtS Pm 1 = -1 / 3 ∧ EtS Pm 2 = 11 / 72 ∧ EtS Pm 3 = -2 / 27 ∧
    EtS Pm 4 = 379 / 10368 := by
  obtain ⟨s0, s1, s2, s3, s4⟩ := sqS_Pm
  have e1 : EtS Pm 1 = -1 / 3 := by
    unfold EtS; rw [invS_succ]; norm_num [Finset.sum_range_succ, invS_zero, s1]
  have e2 : EtS Pm 2 = 11 / 72 := by
    unfold EtS at e1 ⊢; rw [invS_succ]; norm_num [Finset.sum_range_succ, invS_zero, e1, s1, s2]
  have e3 : EtS Pm 3 = -2 / 27 := by
    unfold EtS at e1 e2 ⊢; rw [invS_succ]; norm_num [Finset.sum_range_succ, invS_zero, e1, e2, s1, s2, s3]
  have e4 : EtS Pm 4 = 379 / 10368 := by
    unfold EtS at e1 e2 e3 ⊢; rw [invS_succ]; norm_num [Finset.sum_range_succ, invS_zero, e1, e2, e3, s1, s2, s3, s4]
  exact ⟨by unfold EtS; exact invS_zero _, e1, e2, e3, e4⟩

lemma GtS_Pm : GtS Pm gm 0 = 1 ∧ GtS Pm gm 1 = -5 / 6 ∧ GtS Pm gm 2 = 25 / 36 ∧ GtS Pm gm 3 = -127 / 216 ∧
    GtS Pm gm 4 = 659 / 1296 := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := EtS_Pm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  norm_num [GtS, Finset.sum_range_succ, e0, e1, e2, e3, e4, gm]

set_option maxRecDepth 8000 in
/-- The model jets: `b₀ = 1`, `b₂ = 5/3`, `b₄ = 205/9` (so `(b₂²/b₀ - b₄)/8 = -5/2`). -/
lemma jetB_model_values : jetB Pm gm 0 = 1 ∧ jetB Pm gm 2 = 5 / 3 ∧ jetB Pm gm 4 = 205 / 9 := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := EtS_Pm
  obtain ⟨g0, g1, g2, g3, g4⟩ := GtS_Pm
  refine ⟨?_, ?_, ?_⟩
  · simp [jetB, g0]
  · simp only [jetB, Function.iterate_succ_apply', Function.iterate_zero_apply, dS, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num [e0, e1, e2, e3, e4, g0, g1, g2, g3, g4]
  · simp only [jetB, Function.iterate_succ_apply', Function.iterate_zero_apply, dS, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num [e0, e1, e2, e3, e4, g0, g1, g2, g3, g4]


/-! ### Dependence on finitely many coefficients, and smoothness -/

/-- Two sequences agree up to index `n`. -/
def AgreeTo (n : ℕ) (a a' : ℕ → ℝ) : Prop := ∀ k ≤ n, a k = a' k

lemma AgreeTo.mono {n m : ℕ} {a a' : ℕ → ℝ} (h : AgreeTo n a a') (hm : m ≤ n) : AgreeTo m a a' :=
  fun k hk => h k (hk.trans hm)

lemma agree_qS {n : ℕ} {P P' : ℕ → ℝ} (h : AgreeTo (n + 2) P P') : AgreeTo n (qS P) (qS P') :=
  fun k hk => by unfold qS; rw [h (k + 2) (by omega)]

lemma agree_sqS {n : ℕ} {Q Q' : ℕ → ℝ} (h : AgreeTo n Q Q') : AgreeTo n (sqS Q) (sqS Q') := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | k
    · rw [sqS_zero, sqS_zero]
    · rw [sqS_succ, sqS_succ, h (k + 1) hk]
      congr 2
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      rw [ih (i + 1) (by omega) (by omega), ih (k - i) (by omega) (by omega)]

lemma agree_invS {n : ℕ} {a a' : ℕ → ℝ} (h : AgreeTo n a a') : AgreeTo n (invS a) (invS a') := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | k
    · rw [invS_zero, invS_zero]
    · rw [invS_succ, invS_succ]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      rw [h (i + 1) (by omega), ih (k - i) (by omega) (by omega)]

lemma agree_EtS {n : ℕ} {P P' : ℕ → ℝ} (h : AgreeTo (n + 2) P P') : AgreeTo n (EtS P) (EtS P') := by
  unfold EtS
  refine agree_invS (fun k hk => ?_)
  have := (agree_sqS (agree_qS h)) k hk
  simp only [this]

lemma agree_GtS {n : ℕ} {P P' γ γ' : ℕ → ℝ} (hP : AgreeTo (n + 2) P P') (hγ : AgreeTo n γ γ') :
    AgreeTo n (GtS P γ) (GtS P' γ') := fun k hk => by
  unfold GtS
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  rw [hγ i (by omega), (agree_EtS hP) (k - i) (by omega)]

lemma agree_dS {n : ℕ} {E E' h h' : ℕ → ℝ} (hE : AgreeTo n E E') (hh : AgreeTo (n + 1) h h') :
    AgreeTo n (dS E h) (dS E' h') := fun k hk => by
  unfold dS
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  rw [hh (i + 1) (by omega), hE (k - i) (by omega)]

lemma agree_iter_dS {n : ℕ} {E E' h h' : ℕ → ℝ} (j : ℕ) (hE : AgreeTo (n + j) E E') (hh : AgreeTo (n + j) h h') :
    AgreeTo n ((dS E)^[j] h) ((dS E')^[j] h') := by
  induction j generalizing h h' with
  | zero => simpa using hh
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine ih (hE.mono (by omega)) ?_
    exact agree_dS (n := n + j) (hE.mono (by omega)) (by simpa [add_assoc] using hh)

/-- `jetB` depends only on `P_k` (`k ≤ j + 2`) and `γ_i` (`i ≤ j`). -/
lemma jetB_congr {P P' γ γ' : ℕ → ℝ} (j : ℕ) (hP : AgreeTo (j + 2) P P') (hγ : AgreeTo j γ γ') :
    jetB P γ j = jetB P' γ' j := by
  unfold jetB
  exact agree_iter_dS (n := 0) j (by simpa using agree_EtS hP) (by simpa using agree_GtS hP hγ) 0 le_rfl


section Smooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A parametrised sequence is smooth in the parameter, termwise. -/
def SmSeq (A : V → ℕ → ℝ) : Prop := ∀ k, ContDiff ℝ ∞ (fun v => A v k)

lemma smSeq_qS {P : V → ℕ → ℝ} (h : SmSeq P) : SmSeq (fun v => qS (P v)) := fun k => by
  unfold qS; exact contDiff_const.mul (h (k + 2))

lemma smSeq_sqS {Q : V → ℕ → ℝ} (h : SmSeq Q) : SmSeq (fun v => sqS (Q v)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp only [sqS_zero]; exact contDiff_const
    · have : (fun v => sqS (Q v) (k + 1)) =
          fun v => (Q v (k + 1) - ∑ i ∈ range k, sqS (Q v) (i + 1) * sqS (Q v) (k - i)) / 2 :=
        funext fun v => sqS_succ _ _
      rw [this]
      refine ((h (k + 1)).sub (ContDiff.sum fun i hi => ?_)).div_const 2
      have hi' := Finset.mem_range.mp hi
      exact (ih (i + 1) (by omega)).mul (ih (k - i) (by omega))

lemma smSeq_invS {a : V → ℕ → ℝ} (h : SmSeq a) : SmSeq (fun v => invS (a v)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp only [invS_zero]; exact contDiff_const
    · have : (fun v => invS (a v) (k + 1)) = fun v => -∑ i ∈ range (k + 1), a v (i + 1) * invS (a v) (k - i) :=
        funext fun v => invS_succ _ _
      rw [this]
      refine (ContDiff.sum fun i hi => ?_).neg
      have hi' := Finset.mem_range.mp hi
      exact (h (i + 1)).mul (ih (k - i) (by omega))

lemma smSeq_EtS {P : V → ℕ → ℝ} (h : SmSeq P) : SmSeq (fun v => EtS (P v)) := by
  unfold EtS
  refine smSeq_invS (fun k => ?_)
  exact contDiff_const.mul (smSeq_sqS (smSeq_qS h) k)

lemma smSeq_GtS {P γ : V → ℕ → ℝ} (hP : SmSeq P) (hγ : SmSeq γ) : SmSeq (fun v => GtS (P v) (γ v)) := fun k => by
  unfold GtS
  exact ContDiff.sum fun i _ => (hγ i).mul (smSeq_EtS hP (k - i))

lemma smSeq_dS {E h : V → ℕ → ℝ} (hE : SmSeq E) (hh : SmSeq h) : SmSeq (fun v => dS (E v) (h v)) := fun k => by
  unfold dS
  exact ContDiff.sum fun i _ => (contDiff_const.mul (hh (i + 1))).mul (hE (k - i))

lemma smSeq_iter_dS {E h : V → ℕ → ℝ} (hE : SmSeq E) (hh : SmSeq h) (j : ℕ) :
    SmSeq (fun v => (dS (E v))^[j] (h v)) := by
  induction j with
  | zero => simpa using hh
  | succ j ih =>
    have : (fun v => (dS (E v))^[j + 1] (h v)) = fun v => dS (E v) ((dS (E v))^[j] (h v)) :=
      funext fun v => Function.iterate_succ_apply' _ _ _
    rw [this]
    exact smSeq_dS hE ih

lemma smSeq_jetB {P γ : V → ℕ → ℝ} (hP : SmSeq P) (hγ : SmSeq γ) (j : ℕ) :
    ContDiff ℝ ∞ (fun v => jetB (P v) (γ v) j) :=
  smSeq_iter_dS (smSeq_EtS hP) (smSeq_GtS hP hγ) j 0

end Smooth


/-! ### Lipschitz dependence of the jets on the Taylor coefficients -/

/-- Coordinates `P_0, ..., P_6` of a vector in `ℝ¹²`. -/
def vecP (v : Fin 12 → ℝ) (k : ℕ) : ℝ := if h : k < 7 then v ⟨k, by omega⟩ else 0

/-- Coordinates `γ_0, ..., γ_4` of a vector in `ℝ¹²`. -/
def vecG (v : Fin 12 → ℝ) (k : ℕ) : ℝ := if h : k < 5 then v ⟨7 + k, by omega⟩ else 0

/-- The vector of coordinates of `(P, γ)`. -/
def toVec (P γ : ℕ → ℝ) : Fin 12 → ℝ := fun i => if i.1 < 7 then P i.1 else γ (i.1 - 7)

lemma vecP_toVec (P γ : ℕ → ℝ) {k : ℕ} (hk : k < 7) : vecP (toVec P γ) k = P k := by
  simp [vecP, toVec, hk]

lemma vecG_toVec (P γ : ℕ → ℝ) {k : ℕ} (hk : k < 5) : vecG (toVec P γ) k = γ k := by
  simp [vecG, toVec, hk, show ¬ (7 + k < 7) by omega]

lemma smSeq_vecP : SmSeq (fun v : Fin 12 → ℝ => vecP v) := fun k => by
  by_cases hk : k < 7
  · simp only [vecP, hk, dite_true]; exact (contDiff_pi.mp contDiff_id) _
  · simp only [vecP, hk, dite_false]; exact contDiff_const

lemma smSeq_vecG : SmSeq (fun v : Fin 12 → ℝ => vecG v) := fun k => by
  by_cases hk : k < 5
  · simp only [vecG, hk, dite_true]; exact (contDiff_pi.mp contDiff_id) _
  · simp only [vecG, hk, dite_false]; exact contDiff_const

/-- **Lipschitz dependence of the jets** `b_j = jetB P γ j` (`j ≤ 4`) on `P_2, ..., P_6` and `γ_0, ..., γ_4`, on bounded sets. -/
theorem jetB_lipschitz (j : ℕ) (hj : j ≤ 4) (M : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {P P' γ γ' : ℕ → ℝ} {δ : ℝ},
    (∀ k ≤ 6, |P k| ≤ M ∧ |P' k| ≤ M ∧ |P k - P' k| ≤ δ) →
    (∀ k ≤ 4, |γ k| ≤ M ∧ |γ' k| ≤ M ∧ |γ k - γ' k| ≤ δ) →
    |jetB P γ j - jetB P' γ' j| ≤ K * δ := by
  have hF : ContDiff ℝ ∞ (fun v : Fin 12 → ℝ => jetB (vecP v) (vecG v) j) :=
    smSeq_jetB smSeq_vecP smSeq_vecG j
  have hL : LocallyLipschitzOn (Metric.closedBall (0 : Fin 12 → ℝ) (max M 0))
      (fun v : Fin 12 → ℝ => jetB (vecP v) (vecG v) j) :=
    (hF.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).locallyLipschitz.locallyLipschitzOn
  obtain ⟨K, hK⟩ := hL.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  refine ⟨K, K.2, fun {P P' γ γ' δ} hP hγ => ?_⟩
  set v := toVec P γ
  set v' := toVec P' γ'
  have hv : ∀ i : Fin 12, |v i| ≤ max M 0 := fun i => by
    by_cases hi : i.1 < 7
    · simp only [v, toVec, hi, if_true]; exact (hP i.1 (by omega)).1.trans (le_max_left _ _)
    · simp only [v, toVec, hi, if_false]; exact (hγ (i.1 - 7) (by omega)).1.trans (le_max_left _ _)
  have hv' : ∀ i : Fin 12, |v' i| ≤ max M 0 := fun i => by
    by_cases hi : i.1 < 7
    · simp only [v', toVec, hi, if_true]; exact (hP i.1 (by omega)).2.1.trans (le_max_left _ _)
    · simp only [v', toVec, hi, if_false]; exact (hγ (i.1 - 7) (by omega)).2.1.trans (le_max_left _ _)
  have hmem : v ∈ Metric.closedBall (0 : Fin 12 → ℝ) (max M 0) := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    exact fun i => by rw [Real.norm_eq_abs]; exact hv i
  have hmem' : v' ∈ Metric.closedBall (0 : Fin 12 → ℝ) (max M 0) := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    exact fun i => by rw [Real.norm_eq_abs]; exact hv' i
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hP 0 (by omega)).2.2
  have hdist : dist v v' ≤ δ := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hδ]
    intro i
    rw [Real.norm_eq_abs]
    by_cases hi : i.1 < 7
    · simp only [v, v', toVec, hi, if_true, Pi.sub_apply]; exact (hP i.1 (by omega)).2.2
    · simp only [v, v', toVec, hi, if_false, Pi.sub_apply]; exact (hγ (i.1 - 7) (by omega)).2.2
  have hl := hK.dist_le_mul v hmem v' hmem'
  have e1 : jetB P γ j = jetB (vecP v) (vecG v) j := by
    refine jetB_congr j (fun k hk => ?_) (fun k hk => ?_)
    · rw [vecP_toVec P γ (by omega)]
    · rw [vecG_toVec P γ (by omega)]
  have e2 : jetB P' γ' j = jetB (vecP v') (vecG v') j := by
    refine jetB_congr j (fun k hk => ?_) (fun k hk => ?_)
    · rw [vecP_toVec P' γ' (by omega)]
    · rw [vecG_toVec P' γ' (by omega)]
  rw [e1, e2, ← Real.dist_eq]
  calc dist (jetB (vecP v) (vecG v) j) (jetB (vecP v') (vecG v') j) ≤ K * dist v v' := hl
    _ ≤ K * δ := mul_le_mul_of_nonneg_left hdist K.2

/-- info: 'FormalResearch.SignUncertainty.FctSym.dop_iter_at_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dop_iter_at_one

/-- info: 'FormalResearch.SignUncertainty.FctSym.jetB_model_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jetB_model_values

/-- info: 'FormalResearch.SignUncertainty.FctSym.jetB_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jetB_lipschitz

end FormalResearch.SignUncertainty.FctSym
