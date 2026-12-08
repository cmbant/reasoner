module

public import FormalResearch.ModularBootstrap.FoldTip.QualitativeRigidity
public import FormalResearch.Complex.Hurwitz

/-!
# Zero-Pattern Rigidity under `H4a` (`ft:C5b`, `ft:C5d` zero clause)

Formalises the Hurwitz zero-rigidity conclusions of Theorem FT (`ft:FT`,
`CFT/sign_uncertainty/paper/fold_tip_universality.tex`, conclusions `(C5b)` and the zero clause
of `(C5d)`):

* `shellHBData_G_zero_iff` & `shellHBData_G_orderNat`: for every `D : ShellHBData`, the zeros of
  `D.G` are precisely the (all real) zeros of `airyPQN D.P D.Q`, with order `1` at `t ∈ D.S` and
  order `2` at every other zero `z` (`z.re < D.tm`).
* `shellHBData_deriv_tm_neg`: `(deriv D.G (D.tm : ℂ)).re < 0` (strictly negative terminal slope,
  also used by `TheoremFT.lean` for quantitative `(C5d)` / `(C3)`).
* `even_orderNat_of_nonneg_real`: any real-analytic function nonnegative on a real neighborhood of
  a real zero (and not identically zero) has even analytic order there.
* `ft_C5d_zeros`: under `FoldTipMeasurable`, `FTH1`, `FTH4a`, for any family of near-extremal
  competitors `g c` at Hermite–Biehler level `D`, the holomorphic continuation `Gc c` of
  `g_c(c ξ_c(u))` has:
  1. near each `t ∈ D.S`, for small `r > 0`, a unique zero in `ball (t : ℂ) r`, which is simple
     and real;
  2. near each later zero `z₀` of `airyPQN D.P D.Q` (`z₀.re ∉ D.S`), for small `r > 0`, total zero
     count `2`, consisting either of a unique double real zero or of a conjugate pair `{w, conj w}`
     of simple nonreal zeros;
  3. no other zeros on compact sets away from the zeros of `D.G`.
* `ft_C5b`: specialization to `D = ShellHBData.airy` (simple real zero near `a₁`, double real
  zero or conjugate pair near each `a_n`, `n ≥ 2`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FoldTip

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ArgPrinciple

/-! ### Zero multiplicities and terminal slope of `D.G` -/

lemma shellHBData_G_zero_iff (D : ShellHBData) (z : ℂ) :
    D.G z = 0 ↔ airyPQN D.P D.Q z = 0 := by
  have hprod := D.G_prod_eq z
  have hsign : (((-1 : ℝ) ^ D.S.card : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero D.S.card (by norm_num : (-1 : ℝ) ≠ 0)
  constructor
  · intro hG0
    rw [hG0, zero_mul] at hprod
    have hsq : airyPQN D.P D.Q z ^ 2 = 0 := (mul_eq_zero.mp hprod.symm).resolve_left hsign
    exact sq_eq_zero_iff.mp hsq
  · intro hN0
    have hzr := airyPQ_zero_eq_ofReal D.hHB hN0
    by_cases hzS : z.re ∈ D.S
    · rw [hzr]; exact D.G_eq_zero_on_S z.re hzS
    · have hpr_ne : at47_pr D.S z ≠ 0 := by
        unfold at47_pr
        rw [Finset.prod_ne_zero_iff]
        intro t ht hsub
        have hzt : z = (t : ℂ) := sub_eq_zero.mp hsub
        have hre : z.re = t := by rw [hzt, Complex.ofReal_re]
        exact hzS (hre ▸ ht)
      rw [hN0, zero_pow two_ne_zero, mul_zero] at hprod
      exact (mul_eq_zero.mp hprod).resolve_right hpr_ne

private lemma analyticOrderAt_at47_pr_mem (S : Finset ℝ) {t : ℝ} (ht : t ∈ S) :
    analyticOrderAt (at47_pr S) (t : ℂ) = 1 := by
  classical
  have hfac : at47_pr S = (fun z : ℂ => z - (t : ℂ)) * at47_pr (S.erase t) := by
    ext z; unfold at47_pr; exact (Finset.mul_prod_erase S (fun s => z - (s : ℂ)) ht).symm
  have hlin : AnalyticAt ℂ (fun z : ℂ => z - (t : ℂ)) (t : ℂ) :=
    analyticAt_id.sub analyticAt_const
  have hrest : AnalyticAt ℂ (at47_pr (S.erase t)) (t : ℂ) := by
    unfold at47_pr
    exact Finset.analyticAt_fun_prod (S.erase t) fun s _ => analyticAt_id.sub analyticAt_const
  have h1 : analyticOrderAt (fun z : ℂ => z - (t : ℂ)) (t : ℂ) = 1 := by
    refine hlin.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_self _) ?_
    have hd : HasDerivAt (fun z : ℂ => z - (t : ℂ)) 1 (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).sub_const (t : ℂ)
    rw [hd.deriv]; exact one_ne_zero
  have hne : at47_pr (S.erase t) (t : ℂ) ≠ 0 := by
    unfold at47_pr
    rw [Finset.prod_ne_zero_iff]
    intro s hs hsub
    have hts : (t : ℂ) = (s : ℂ) := sub_eq_zero.mp hsub
    exact (Finset.mem_erase.mp hs).1 (Complex.ofReal_injective hts.symm)
  have h2 : analyticOrderAt (at47_pr (S.erase t)) (t : ℂ) = 0 :=
    hrest.analyticOrderAt_eq_zero.mpr hne
  rw [hfac, analyticOrderAt_mul hlin hrest, h1, h2, add_zero]

private lemma analyticOrderAt_at47_pr_notMem (S : Finset ℝ) {z : ℂ} (hz : ∀ t ∈ S, z ≠ (t : ℂ)) :
    analyticOrderAt (at47_pr S) z = 0 := by
  have han : AnalyticAt ℂ (at47_pr S) z := by
    unfold at47_pr
    exact Finset.analyticAt_fun_prod S fun s _ => analyticAt_id.sub analyticAt_const
  refine han.analyticOrderAt_eq_zero.mpr ?_
  unfold at47_pr
  rw [Finset.prod_ne_zero_iff]
  intro t ht hsub
  exact hz t ht (sub_eq_zero.mp hsub)

/-- Zero multiplicities of `D.G`: order `1` at `t ∈ D.S`, order `2` at every other zero of
`airyPQN D.P D.Q`, and order `0` elsewhere. -/
theorem shellHBData_G_orderNat (D : ShellHBData) (z : ℂ) :
    analyticOrderNatAt D.G z =
      if airyPQN D.P D.Q z = 0 then (if z.re ∈ D.S then 1 else 2) else 0 := by
  by_cases hN0 : airyPQN D.P D.Q z = 0
  · simp only [hN0, ↓reduceIte]
    have hzr := airyPQ_zero_eq_ofReal D.hHB hN0
    have hN_an : AnalyticAt ℂ (airyPQN D.P D.Q) z := (differentiable_airyPQN D.P D.Q).analyticAt z
    have hN'_ne : deriv (airyPQN D.P D.Q) z ≠ 0 := by
      rw [deriv_airyPQN]
      have hre := (hb_zero_weight_pos_all D (hzr ▸ hN0)).2
      intro h0; apply hre; rw [← hzr, h0, Complex.zero_re]
    have hN_ord : analyticOrderAt (airyPQN D.P D.Q) z = 1 :=
      hN_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hN0 hN'_ne
    have hG_an : AnalyticAt ℂ D.G z := D.G_diff.analyticAt z
    have hpr_an : AnalyticAt ℂ (at47_pr D.S) z := by
      unfold at47_pr
      exact Finset.analyticAt_fun_prod D.S fun s _ => analyticAt_id.sub analyticAt_const
    have hprod_fun : D.G * at47_pr D.S =
        (fun _ : ℂ => (((-1 : ℝ) ^ D.S.card : ℝ) : ℂ)) * (airyPQN D.P D.Q) ^ 2 :=
      funext D.G_prod_eq
    have hsign : (((-1 : ℝ) ^ D.S.card : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero D.S.card (by norm_num : (-1 : ℝ) ≠ 0)
    have hrhs_ord : analyticOrderAt ((fun _ : ℂ => (((-1 : ℝ) ^ D.S.card : ℝ) : ℂ)) * (airyPQN D.P D.Q) ^ 2) z = 2 := by
      rw [analyticOrderAt_mul analyticAt_const (hN_an.pow 2),
        analyticAt_const.analyticOrderAt_eq_zero.mpr hsign, zero_add,
        analyticOrderAt_pow hN_an, hN_ord]
      norm_num
    have hlhs_ord : analyticOrderAt D.G z + analyticOrderAt (at47_pr D.S) z = 2 := by
      rw [← analyticOrderAt_mul hG_an hpr_an, hprod_fun, hrhs_ord]
    by_cases hzS : z.re ∈ D.S
    · simp only [hzS, ↓reduceIte]
      have hpr1 : analyticOrderAt (at47_pr D.S) z = 1 := by
        rw [hzr]; exact analyticOrderAt_at47_pr_mem D.S hzS
      rw [hpr1] at hlhs_ord
      have hG1 : analyticOrderAt D.G z = 1 := by
        cases h : analyticOrderAt D.G z with
        | top => rw [h] at hlhs_ord; simp at hlhs_ord
        | coe n =>
          rw [h] at hlhs_ord
          have hn : n + 1 = 2 := by exact_mod_cast hlhs_ord
          have : n = 1 := by omega
          subst this; rfl
      simp [analyticOrderNatAt, hG1]
    · simp only [hzS, ↓reduceIte]
      have hpr0 : analyticOrderAt (at47_pr D.S) z = 0 :=
        analyticOrderAt_at47_pr_notMem D.S fun t ht hzt => hzS ((by rw [hzt, Complex.ofReal_re] : z.re = t) ▸ ht)
      rw [hpr0, add_zero] at hlhs_ord
      simp [analyticOrderNatAt, hlhs_ord]
  · simp only [hN0, ↓reduceIte]
    have hGne : D.G z ≠ 0 := fun h0 => hN0 ((shellHBData_G_zero_iff D z).mp h0)
    have hG0 : analyticOrderAt D.G z = 0 := (D.G_diff.analyticAt z).analyticOrderAt_eq_zero.mpr hGne
    simp [analyticOrderNatAt, hG0]

/-- Strictly negative terminal slope `(deriv D.G (D.tm : ℂ)).re < 0` for every `D : ShellHBData`. -/
theorem shellHBData_deriv_tm_neg (D : ShellHBData) : (deriv D.G (D.tm : ℂ)).re < 0 := by
  have hord : analyticOrderNatAt D.G (D.tm : ℂ) = 1 := by
    rw [shellHBData_G_orderNat]; simp [D.S_zero D.tm_mem, D.tm_mem]
  have hd_ne : deriv D.G (D.tm : ℂ) ≠ 0 := D.G_deriv_ne_zero D.tm D.tm_mem
  have him0 : (deriv D.G (D.tm : ℂ)).im = 0 := by
    have hder : HasDerivAt (fun t : ℝ => (D.G (t : ℂ)).im) (deriv D.G (D.tm : ℂ)).im D.tm :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt D.tm (D.G_diff (D.tm : ℂ)).hasDerivAt.comp_ofReal
    have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 D.tm := hasDerivAt_const D.tm 0
    have heq : (fun t : ℝ => (D.G (t : ℂ)).im) = fun _ => 0 := funext D.G_real
    rw [heq] at hder
    exact hder.unique hconst
  have hre_ne : (deriv D.G (D.tm : ℂ)).re ≠ 0 := fun h0 => hd_ne (Complex.ext h0 him0)
  have hre_le : (deriv D.G (D.tm : ℂ)).re ≤ 0 := by
    have hder : HasDerivAt (fun t : ℝ => (D.G (t : ℂ)).re) (deriv D.G (D.tm : ℂ)).re D.tm :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt D.tm (D.G_diff (D.tm : ℂ)).hasDerivAt.comp_ofReal
    have hnonpos : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ),
        t⁻¹ • ((D.G ((D.tm + t : ℝ) : ℂ)).re - (D.G (D.tm : ℂ)).re) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_neg : t < 0 := ht
      have hG_nn : 0 ≤ (D.G ((D.tm + t : ℝ) : ℂ)).re := D.G_nonneg_left (D.tm + t) (by linarith only [ht_neg])
      rw [D.G_eq_zero_on_S D.tm D.tm_mem, Complex.zero_re, sub_zero, smul_eq_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht_neg.le) hG_nn
    exact le_of_tendsto hder.tendsto_slope_zero_left hnonpos
  exact lt_of_le_of_ne hre_le hre_ne

/-- `∫ x : ℝ, ‖D.G (x : ℂ)‖ > 0` for every `D : ShellHBData`. -/
lemma shellHBData_norm_integral_pos (D : ShellHBData) : 0 < ∫ x : ℝ, ‖D.G (x : ℂ)‖ := by
  have hcont : Continuous (fun x : ℝ => ‖D.G (x : ℂ)‖) :=
    continuous_norm.comp (D.G_diff.continuous.comp Complex.continuous_ofReal)
  have hint : Integrable (fun x : ℝ => ‖D.G (x : ℂ)‖) := D.G_int.norm
  have hnn : 0 ≤ fun x : ℝ => ‖D.G (x : ℂ)‖ := fun _ => norm_nonneg _
  have hpos_pt : ∃ x : ℝ, 0 < ‖D.G (x : ℂ)‖ := by
    by_contra h0
    push Not at h0
    have hG_real0 : ∀ x : ℝ, D.G (x : ℂ) = 0 := fun x => norm_le_zero_iff.mp (h0 x)
    have hder : HasDerivAt (fun x : ℝ => D.G (x : ℂ)) (deriv D.G (D.tm : ℂ)) D.tm :=
      (D.G_diff (D.tm : ℂ)).hasDerivAt.comp_ofReal
    have hconst : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 D.tm := hasDerivAt_const D.tm 0
    have heq : (fun x : ℝ => D.G (x : ℂ)) = fun _ => 0 := funext hG_real0
    rw [heq] at hder
    exact D.G_deriv_ne_zero D.tm D.tm_mem (hder.unique hconst)
  obtain ⟨x₀, hx₀⟩ := hpos_pt
  have hsupp : Function.support (fun x : ℝ => ‖D.G (x : ℂ)‖) = {b : ℝ | 0 < ‖D.G (b : ℂ)‖} := by
    ext x; simp [Function.mem_support, norm_pos_iff]
  exact (integral_pos_iff_support_of_nonneg hnn hint).mpr
    (hsupp ▸ (isOpen_lt continuous_const hcont).measure_pos volume ⟨x₀, hx₀⟩)

/-! ### Real-analytic nonnegativity forces even zero multiplicity -/

/-- A function analytic at `x₀ ∈ ℝ`, real-valued and nonnegative on `(x₀ - δ, x₀ + δ)`, and not
identically zero near `x₀`, has **even** analytic order at `x₀`. -/
lemma even_orderNat_of_nonneg_real {f : ℂ → ℂ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (han : AnalyticAt ℂ f (x₀ : ℂ)) (hnz : analyticOrderAt f (x₀ : ℂ) ≠ ⊤)
    (hreal : ∀ x : ℝ, |x - x₀| < δ → (f (x : ℂ)).im = 0)
    (hnn : ∀ x : ℝ, |x - x₀| < δ → 0 ≤ (f (x : ℂ)).re) :
    Even (analyticOrderNatAt f (x₀ : ℂ)) := by
  set n := analyticOrderNatAt f (x₀ : ℂ)
  obtain ⟨g, hgan, hg0, hev⟩ := han.analyticOrderAt_ne_top.mp hnz
  have hcont_g : ContinuousAt g (x₀ : ℂ) := hgan.continuousAt
  have htend_add : Tendsto (fun t : ℝ => ((x₀ + t : ℝ) : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (x₀ : ℂ)) := by
    have h1 : Tendsto (fun t : ℝ => x₀ + t) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
      simpa using (tendsto_const_nhds (x := x₀)).add (tendsto_id (α := ℝ) (x := 𝓝 (0 : ℝ)))
    exact (Complex.continuous_ofReal.continuousAt (x := x₀)).tendsto.comp h1
  have hg_real_nhds : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), (g ((x₀ + t : ℝ) : ℂ)).im = 0 := by
    have h2 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), f ((x₀ + t : ℝ) : ℂ) = (t : ℂ) ^ n * g ((x₀ + t : ℝ) : ℂ) := by
      filter_upwards [htend_add.eventually hev] with t ht
      simpa [n, smul_eq_mul, add_sub_cancel_left] using ht
    have h3 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < δ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht; simpa [Real.dist_eq] using ht
    filter_upwards [nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with t ht htd ht0
    have hf_im : (f ((x₀ + t : ℝ) : ℂ)).im = 0 := hreal (x₀ + t) (by simpa using htd)
    rw [ht, show (t : ℂ) ^ n = ((t ^ n : ℝ) : ℂ) by simp, Complex.im_ofReal_mul] at hf_im
    exact (mul_eq_zero.mp hf_im).resolve_left (pow_ne_zero n ht0)
  have hg_im0 : (g (x₀ : ℂ)).im = 0 := by
    have htend : Tendsto (fun t : ℝ => (g ((x₀ + t : ℝ) : ℂ)).im) (𝓝[≠] (0 : ℝ)) (𝓝 (g (x₀ : ℂ)).im) :=
      ((Complex.continuous_im.continuousAt.comp hcont_g).tendsto.comp htend_add).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hg_real_nhds.mono fun _ h => h.symm))
  have hg_re_ne : (g (x₀ : ℂ)).re ≠ 0 := fun h0 => hg0 (Complex.ext h0 hg_im0)
  by_contra hnot_even
  have hodd : Odd n := Nat.not_even_iff_odd.mp hnot_even
  have hsame : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      |(g ((x₀ + t : ℝ) : ℂ)).re - (g (x₀ : ℂ)).re| < |(g (x₀ : ℂ)).re| / 2 ∧
      |t| < δ ∧ f ((x₀ + t : ℝ) : ℂ) = (t : ℂ) ^ n * g ((x₀ + t : ℝ) : ℂ) := by
    have hcont_re : Tendsto (fun t : ℝ => (g ((x₀ + t : ℝ) : ℂ)).re) (𝓝 (0 : ℝ)) (𝓝 (g (x₀ : ℂ)).re) :=
      (Complex.continuous_re.continuousAt.comp hcont_g).tendsto.comp htend_add
    have h1 := Metric.tendsto_nhds.mp hcont_re (|(g (x₀ : ℂ)).re| / 2) (by positivity)
    have h2 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < δ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht; simpa [Real.dist_eq] using ht
    have h3 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), f ((x₀ + t : ℝ) : ℂ) = (t : ℂ) ^ n * g ((x₀ + t : ℝ) : ℂ) := by
      filter_upwards [htend_add.eventually hev] with t ht
      simpa [n, smul_eq_mul, add_sub_cancel_left] using ht
    filter_upwards [h1, h2, h3] with t h1t h2t h3t
    exact ⟨by simpa [Real.dist_eq] using h1t, h2t, h3t⟩
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hsame
  let t : ℝ := η / 2
  have ht_pos : 0 < t := by positivity
  have htp := hη (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp only [t]; linarith only [hη_pos])
  have htm := hη (y := -t) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]; dsimp only [t]; linarith only [hη_pos])
  have hfp : (f ((x₀ + t : ℝ) : ℂ)).re = t ^ n * (g ((x₀ + t : ℝ) : ℂ)).re := by
    rw [htp.2.2, show (t : ℂ) ^ n = ((t ^ n : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  have hfm : (f ((x₀ + -t : ℝ) : ℂ)).re = (-t) ^ n * (g ((x₀ + -t : ℝ) : ℂ)).re := by
    rw [htm.2.2, show ((-t : ℝ) : ℂ) ^ n = (((-t) ^ n : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  have hf_nn_p : 0 ≤ (f ((x₀ + t : ℝ) : ℂ)).re := hnn (x₀ + t) (by simpa using htp.2.1)
  have hf_nn_m : 0 ≤ (f ((x₀ + -t : ℝ) : ℂ)).re := hnn (x₀ + -t) (by simpa using htm.2.1)
  have ht_pow_pos : 0 < t ^ n := pow_pos ht_pos n
  have hneg_pow : (-t) ^ n = -(t ^ n) := hodd.neg_pow t
  rcases lt_or_gt_of_ne hg_re_ne with hlt | hgt
  · have habs : |(g (x₀ : ℂ)).re| = -(g (x₀ : ℂ)).re := abs_of_neg hlt
    have hgp : (g ((x₀ + t : ℝ) : ℂ)).re < 0 := by
      have := (abs_lt.mp htp.1).2; linarith only [this, habs, hlt]
    rw [hfp] at hf_nn_p
    nlinarith only [hf_nn_p, ht_pow_pos, hgp]
  · have habs : |(g (x₀ : ℂ)).re| = (g (x₀ : ℂ)).re := abs_of_pos hgt
    have hgm : 0 < (g ((x₀ + -t : ℝ) : ℂ)).re := by
      have := (abs_lt.mp htm.1).1; linarith only [this, habs, hgt]
    rw [hfm, hneg_pow] at hf_nn_m
    nlinarith only [hf_nn_m, ht_pow_pos, hgm]

/-! ### Schwarz reflection and `zeroCount = 1, 2` classifications -/

private lemma schwarz_reflection_ball {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R))
    (hreal : ∀ x : ℝ, |x| < R → (f (x : ℂ)).im = 0) :
    ∀ z ∈ ball (0 : ℂ) R, f (starRingEnd ℂ z) = starRingEnd ℂ (f z) := by
  let g : ℂ → ℂ := fun z => starRingEnd ℂ (f (starRingEnd ℂ z))
  have hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := by
    have hdiff : DifferentiableOn ℂ g (ball (0 : ℂ) R) := by
      intro w hw
      have hwc : starRingEnd ℂ w ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_conj]; exact mem_ball_zero_iff.mp hw
      have hdw : HasDerivAt f (deriv f (starRingEnd ℂ w)) (starRingEnd ℂ w) :=
        (hf (starRingEnd ℂ w) hwc).differentiableAt.hasDerivAt
      have hgw : HasDerivAt g (starRingEnd ℂ (deriv f (starRingEnd ℂ w))) w := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hdw
        have ht : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [self_mem_nhdsWithin] with t ht0
          exact (map_ne_zero _).mpr ht0
        have hcomp := Complex.continuous_conj.continuousAt.tendsto.comp (h1.comp ht)
        refine hcomp.congr fun t => ?_
        dsimp only [g, Function.comp_apply]
        simp only [smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, Complex.conj_conj]
      exact hgw.differentiableAt.differentiableWithinAt
    exact hdiff.analyticOnNhd isOpen_ball
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = f z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨V, hV_open, h0V, hVU⟩ := mem_nhdsWithin.mp hU
    obtain ⟨δ, hδ_pos, hδV⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    let t : ℝ := min (δ / 2) (R / 2)
    have ht_pos : 0 < t := by positivity
    refine ⟨(t : ℂ), hVU ⟨hδV ?_, Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      linarith only [min_le_left (δ / 2) (R / 2), hδ_pos]
    · dsimp only [g]
      have ht_R : |t| < R := by rw [abs_of_pos ht_pos]; linarith only [min_le_right (δ / 2) (R / 2), hR]
      rw [Complex.conj_ofReal]
      exact Complex.conj_eq_iff_im.mpr (hreal t ht_R)
  have heq : EqOn g f (ball (0 : ℂ) R) :=
    hg.eqOn_of_preconnected_of_frequently_eq hf (convex_ball (0 : ℂ) R).isPreconnected
      (mem_ball_self hR) hfreq
  intro z hz
  have h2 := congrArg (starRingEnd ℂ) (heq hz)
  simpa [g] using h2

private lemma zeroCount_one_real_simple {f : ℂ → ℂ} {x₀ r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hf : DifferentiableOn ℂ f (ball (x₀ : ℂ) R))
    (hsph : ∀ z ∈ sphere (x₀ : ℂ) r, f z ≠ 0)
    (hsym : ∀ z ∈ ball (x₀ : ℂ) r, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    (hcount : zeroCount f (x₀ : ℂ) r = 1) :
    ∃ x : ℝ, |x - x₀| < r ∧ f (x : ℂ) = 0 ∧ analyticOrderNatAt f (x : ℂ) = 1 ∧
      ∀ z ∈ ball (x₀ : ℂ) r, f z = 0 → z = (x : ℂ) := by
  obtain ⟨hw0, hfw0⟩ := exists_nonzero_of_sphere hr hrR hsph
  have hfin := support_orderNat_finite hf hw0 hfw0 hrR
  have hsum : ∑ z ∈ hfin.toFinset, analyticOrderNatAt f z = 1 := by
    rw [← hcount]; unfold zeroCount
    rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hfin]
  obtain ⟨z, hz, hfz⟩ := exists_zero_of_zeroCount_ne_zero (by omega : zeroCount f (x₀ : ℂ) r ≠ 0)
  have hzc : starRingEnd ℂ z ∈ ball (x₀ : ℂ) r := by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    rw [show starRingEnd ℂ z - (x₀ : ℂ) = starRingEnd ℂ (z - (x₀ : ℂ)) by simp, Complex.norm_conj]; exact hz
  have hfzc : f (starRingEnd ℂ z) = 0 := by rw [hsym z hz, hfz, map_zero]
  have hzz := eq_of_zeroCount_eq_one hf hr hrR hsph hcount hz hzc hfz hfzc
  have him : z.im = 0 := by
    have := congrArg Complex.im hzz; simp at this; linarith only [this]
  have hzeq : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
  have hx_lt : |z.re - x₀| < r := by
    have h1 : ‖z - (x₀ : ℂ)‖ < r := by rw [← dist_eq_norm]; exact mem_ball.mp hz
    have h2 : |(z - (x₀ : ℂ)).re| ≤ ‖z - (x₀ : ℂ)‖ := Complex.abs_re_le_norm _
    simpa using lt_of_le_of_lt h2 h1
  have hmem : z ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ⟨hz, (orderNat_ne_zero_iff hf hw0 hfw0 (ball_subset_ball hrR.le hz)).mpr hfz⟩
  have hpos : 1 ≤ analyticOrderNatAt f z :=
    Nat.pos_of_ne_zero ((orderNat_ne_zero_iff hf hw0 hfw0 (ball_subset_ball hrR.le hz)).mpr hfz)
  have hle1 : analyticOrderNatAt f z ≤ 1 := by
    rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  have hord1 : analyticOrderNatAt f (z.re : ℂ) = 1 := by rw [hzeq]; exact le_antisymm hle1 hpos
  refine ⟨z.re, hx_lt, by rw [hzeq]; exact hfz, hord1, fun w hw hfw => ?_⟩
  rw [hzeq]; exact eq_of_zeroCount_eq_one hf hr hrR hsph hcount hw hz hfw hfz

private lemma zeroCount_two_dichotomy {f : ℂ → ℂ} {x₀ r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hf : DifferentiableOn ℂ f (ball (x₀ : ℂ) R))
    (hsph : ∀ z ∈ sphere (x₀ : ℂ) r, f z ≠ 0)
    (hsym : ∀ z ∈ ball (x₀ : ℂ) r, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    (hnn_real : ∀ x : ℝ, |x - x₀| < r → 0 ≤ (f (x : ℂ)).re)
    (hcount : zeroCount f (x₀ : ℂ) r = 2) :
    (∃ x : ℝ, |x - x₀| < r ∧ f (x : ℂ) = 0 ∧ analyticOrderNatAt f (x : ℂ) = 2 ∧
      ∀ z ∈ ball (x₀ : ℂ) r, f z = 0 → z = (x : ℂ)) ∨
    (∃ w : ℂ, w ∈ ball (x₀ : ℂ) r ∧ 0 < w.im ∧ f w = 0 ∧ f (starRingEnd ℂ w) = 0 ∧
      analyticOrderNatAt f w = 1 ∧ analyticOrderNatAt f (starRingEnd ℂ w) = 1 ∧
      ∀ z ∈ ball (x₀ : ℂ) r, f z = 0 → z = w ∨ z = starRingEnd ℂ w) := by
  obtain ⟨hw0, hfw0⟩ := exists_nonzero_of_sphere hr hrR hsph
  have hfin := support_orderNat_finite hf hw0 hfw0 hrR
  have hsum : ∑ z ∈ hfin.toFinset, analyticOrderNatAt f z = 2 := by
    rw [← hcount]; unfold zeroCount
    rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hmem : ∀ z ∈ ball (x₀ : ℂ) r, f z = 0 → z ∈ hfin.toFinset := fun z hz hfz =>
    hfin.mem_toFinset.mpr ⟨hz, (orderNat_ne_zero_iff hf hw0 hfw0 (ball_subset_ball hrR.le hz)).mpr hfz⟩
  have hord_pos : ∀ z ∈ ball (x₀ : ℂ) r, f z = 0 → 1 ≤ analyticOrderNatAt f z := fun z hz hfz =>
    Nat.pos_of_ne_zero ((orderNat_ne_zero_iff hf hw0 hfw0 (ball_subset_ball hrR.le hz)).mpr hfz)
  obtain ⟨z₁, hz₁, hfz₁⟩ := exists_zero_of_zeroCount_ne_zero (by omega : zeroCount f (x₀ : ℂ) r ≠ 0)
  by_cases him1 : z₁.im = 0
  · left
    have hz1_eq : (z₁.re : ℂ) = z₁ := Complex.ext rfl (by simp [him1])
    have hx1_lt : |z₁.re - x₀| < r := by
      have h1 : ‖z₁ - (x₀ : ℂ)‖ < r := by rw [← dist_eq_norm]; exact mem_ball.mp hz₁
      have h2 : |(z₁ - (x₀ : ℂ)).re| ≤ ‖z₁ - (x₀ : ℂ)‖ := Complex.abs_re_le_norm _
      simpa using lt_of_le_of_lt h2 h1
    have hδ : 0 < r - |z₁.re - x₀| := by linarith only [hx1_lt]
    have hz1_R : (z₁.re : ℂ) ∈ ball (x₀ : ℂ) R := by rw [hz1_eq]; exact ball_subset_ball hrR.le hz₁
    have han1 : AnalyticAt ℂ f (z₁.re : ℂ) := (hf.analyticOnNhd isOpen_ball) (z₁.re : ℂ) hz1_R
    have hnz1 : analyticOrderAt f (z₁.re : ℂ) ≠ ⊤ := order_ne_top hf hw0 hfw0 hz1_R
    have hreal1 : ∀ x : ℝ, |x - z₁.re| < r - |z₁.re - x₀| → (f (x : ℂ)).im = 0 := by
      intro x hx
      have hx_ball : (x : ℂ) ∈ ball (x₀ : ℂ) r := by
        rw [mem_ball, dist_eq_norm, show (x : ℂ) - (x₀ : ℂ) = ((x - x₀ : ℝ) : ℂ) by simp,
          Complex.norm_real, Real.norm_eq_abs]
        have htr : |x - x₀| ≤ |x - z₁.re| + |z₁.re - x₀| := by
          simpa [sub_add_sub_cancel] using abs_add_le (x - z₁.re) (z₁.re - x₀)
        linarith only [htr, hx]
      have hconj := hsym (x : ℂ) hx_ball
      rw [Complex.conj_ofReal] at hconj
      exact Complex.conj_eq_iff_im.mp hconj.symm
    have hnn1 : ∀ x : ℝ, |x - z₁.re| < r - |z₁.re - x₀| → 0 ≤ (f (x : ℂ)).re := by
      intro x hx
      refine hnn_real x ?_
      have htr : |x - x₀| ≤ |x - z₁.re| + |z₁.re - x₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (x - z₁.re) (z₁.re - x₀)
      linarith only [htr, hx]
    have heven := even_orderNat_of_nonneg_real hδ han1 hnz1 hreal1 hnn1
    have hpos1 : 1 ≤ analyticOrderNatAt f (z₁.re : ℂ) := by rw [hz1_eq]; exact hord_pos z₁ hz₁ hfz₁
    have hge2 : 2 ≤ analyticOrderNatAt f (z₁.re : ℂ) := by obtain ⟨k, hk⟩ := heven; omega
    have hle2 : analyticOrderNatAt f (z₁.re : ℂ) ≤ 2 := by
      rw [← hsum, hz1_eq]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hmem z₁ hz₁ hfz₁)
    have hord2 : analyticOrderNatAt f (z₁.re : ℂ) = 2 := le_antisymm hle2 hge2
    refine ⟨z₁.re, hx1_lt, by rw [hz1_eq]; exact hfz₁, hord2, fun z hz hfz => ?_⟩
    by_contra hne
    have hpair : ∑ u ∈ ({(z₁.re : ℂ), z} : Finset ℂ), analyticOrderNatAt f u ≤
        ∑ u ∈ hfin.toFinset, analyticOrderNatAt f u := by
      refine Finset.sum_le_sum_of_subset fun u hu => ?_
      rcases Finset.mem_insert.mp hu with rfl | hu
      · rw [hz1_eq]; exact hmem z₁ hz₁ hfz₁
      · rw [Finset.mem_singleton.mp hu]; exact hmem _ hz hfz
    rw [Finset.sum_pair (Ne.symm hne), hord2, hsum] at hpair
    have hpos_z := hord_pos z hz hfz
    omega
  · right
    let w : ℂ := if 0 < z₁.im then z₁ else starRingEnd ℂ z₁
    have hw_conj : starRingEnd ℂ z₁ ∈ ball (x₀ : ℂ) r := by
      rw [mem_ball, dist_eq_norm] at hz₁ ⊢
      rw [show starRingEnd ℂ z₁ - (x₀ : ℂ) = starRingEnd ℂ (z₁ - (x₀ : ℂ)) by simp, Complex.norm_conj]
      exact hz₁
    have hfz1c : f (starRingEnd ℂ z₁) = 0 := by rw [hsym z₁ hz₁, hfz₁, map_zero]
    have hw_ball : w ∈ ball (x₀ : ℂ) r := by dsimp only [w]; split_ifs; exact hz₁; exact hw_conj
    have hw_im : 0 < w.im := by
      dsimp only [w]; split_ifs with h
      · exact h
      · rw [Complex.conj_im]; linarith only [lt_of_le_of_ne (le_of_not_gt h) him1]
    have hfw : f w = 0 := by dsimp only [w]; split_ifs; exact hfz₁; exact hfz1c
    have hwc_ball : starRingEnd ℂ w ∈ ball (x₀ : ℂ) r := by
      rw [mem_ball, dist_eq_norm] at hw_ball ⊢
      rw [show starRingEnd ℂ w - (x₀ : ℂ) = starRingEnd ℂ (w - (x₀ : ℂ)) by simp, Complex.norm_conj]
      exact hw_ball
    have hfwc : f (starRingEnd ℂ w) = 0 := by rw [hsym w hw_ball, hfw, map_zero]
    have hne_wc : w ≠ starRingEnd ℂ w := by
      intro h; have := congrArg Complex.im h; simp at this; linarith only [this, hw_im]
    have hpos_w := hord_pos w hw_ball hfw
    have hpos_wc := hord_pos (starRingEnd ℂ w) hwc_ball hfwc
    have hpair_le : ∑ u ∈ ({w, starRingEnd ℂ w} : Finset ℂ), analyticOrderNatAt f u ≤
        ∑ u ∈ hfin.toFinset, analyticOrderNatAt f u := by
      refine Finset.sum_le_sum_of_subset fun u hu => ?_
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hmem _ hw_ball hfw
      · rw [Finset.mem_singleton.mp hu]; exact hmem _ hwc_ball hfwc
    rw [Finset.sum_pair hne_wc, hsum] at hpair_le
    have hord_w : analyticOrderNatAt f w = 1 := by omega
    have hord_wc : analyticOrderNatAt f (starRingEnd ℂ w) = 1 := by omega
    refine ⟨w, hw_ball, hw_im, hfw, hfwc, hord_w, hord_wc, fun z hz hfz => ?_⟩
    by_contra hnot
    push Not at hnot
    have htri : ∑ u ∈ ({w, starRingEnd ℂ w, z} : Finset ℂ), analyticOrderNatAt f u ≤
        ∑ u ∈ hfin.toFinset, analyticOrderNatAt f u := by
      refine Finset.sum_le_sum_of_subset fun u hu => ?_
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hmem _ hw_ball hfw
      · rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hmem _ hwc_ball hfwc
        · rw [Finset.mem_singleton.mp hu]; exact hmem _ hz hfz
    have hw_not : w ∉ ({starRingEnd ℂ w, z} : Finset ℂ) := by simp [hne_wc, Ne.symm hnot.1]
    have hwc_not : starRingEnd ℂ w ∉ ({z} : Finset ℂ) := by simp [Ne.symm hnot.2]
    rw [Finset.sum_insert hw_not, Finset.sum_insert hwc_not, Finset.sum_singleton,
      hord_w, hord_wc, hsum] at htri
    have hpos_z := hord_pos z hz hfz
    omega

/-! ### Holomorphic continuation of `g_c(c ξ_c(u))` and Hurwitz zero rigidity (`ft:C5d`, `ft:C5b`) -/

/-- Under `H4a`, `G_c(u) = -M[g] Ψ̃^h_g(u) / W_c(u)` agrees with `g(c ξ_c(u))` on the real chart
interval and has the exact same zeros and analytic orders as `Ψ̃^h_g` wherever `W_c ≠ 0`. -/
lemma ft_holo_continuation_eq_ev {S : FoldTipSetting} {ch : FTChart S.scale}
    {a0 c : ℝ} {g : S.Comp} {Ψh : ℂ → ℂ} {T : ℝ}
    (hcMin : S.cMin ≤ c) (hc_pos : 0 < c)
    (hdisc : closedBall (0 : ℂ) (discRadius a0 c) ⊆ ch.uc c '' ball (S.scale.slope : ℂ) ch.r0)
    (hfeas : S.feasible c T g)
    (hreal_eq : ∀ u : ℝ, |u| ≤ discRadius a0 c →
      (Ψh (u : ℂ)).im = 0 ∧ ch.PsiT S c g u = (Ψh (u : ℂ)).re)
    {u : ℝ} (hu_disc : |u| ≤ discRadius a0 c) (hxi_pos : 0 < (ch.xic c (u : ℂ)).re) :
    -((S.M c g : ℝ) : ℂ) * Ψh (u : ℂ) / ch.W S c (u : ℂ) =
      ((S.ev g (c * (ch.xic c (u : ℂ)).re) : ℝ) : ℂ) := by
  have hreal_xic := (ch.xic_real_properties hc_pos hdisc).1 u hu_disc
  have hxic_eq : ch.xic c (u : ℂ) = ((ch.xic c (u : ℂ)).re : ℂ) := Complex.ext rfl hreal_xic.1
  have hd_neg : (deriv (ch.xic c) (u : ℂ)).re < 0 := hreal_xic.2.2.2.2.1
  have hd_eq : deriv (ch.xic c) (u : ℂ) = (((deriv (ch.xic c) (u : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl hreal_xic.2.2.2.1
  have hd_norm : ‖deriv (ch.xic c) (u : ℂ)‖ = -(deriv (ch.xic c) (u : ℂ)).re := hreal_xic.2.2.2.2.2
  have hcx_pos : 0 < c * (ch.xic c (u : ℂ)).re := mul_pos hc_pos hxi_pos
  have hW_eq : ch.W S c (u : ℂ) =
      ((-(c * S.rho c (c * (ch.xic c (u : ℂ)).re) * ‖deriv (ch.xic c) (u : ℂ)‖) : ℝ) : ℂ) := by
    unfold FTChart.W
    conv_lhs => rw [hxic_eq, hd_eq]
    rw [show (c : ℂ) * ((ch.xic c (u : ℂ)).re : ℂ) = ((c * (ch.xic c (u : ℂ)).re : ℝ) : ℂ) by simp,
      S.rhoC_ofReal c hcMin _ hcx_pos, hd_norm]
    push_cast; ring
  have hΨ_eq : Ψh (u : ℂ) = ((ch.PsiT S c g u : ℝ) : ℂ) :=
    Complex.ext (hreal_eq u hu_disc).2.symm (hreal_eq u hu_disc).1
  have hM_pos : 0 < S.M c g := S.normPos c hcMin T g hfeas
  have hPsiT_def : ch.PsiT S c g u =
      S.ev g (c * (ch.xic c (u : ℂ)).re) * S.rho c (c * (ch.xic c (u : ℂ)).re) / S.M c g *
        (c * ‖deriv (ch.xic c) (u : ℂ)‖) := rfl
  rw [hΨ_eq, hW_eq, hPsiT_def]
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hrho_ne : (S.rho c (c * (ch.xic c (u : ℂ)).re) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (S.rho_pos c hcMin _ hcx_pos).ne'
  have hd_ne : (‖deriv (ch.xic c) (u : ℂ)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith only [hd_neg, hd_norm])
  have hM_ne : ((S.M c g : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
  push_cast
  field_simp [hc_ne, hrho_ne, hd_ne, hM_ne]

/-- **All-level zero-pattern rigidity (`ft:C5d` zero clause)** under `FoldTipMeasurable`, `FTH1`,
and `FTH4a`: for any Hermite–Biehler data `D : ShellHBData` and any near-extremal family `g c`
with `T c = ξ_* c - (D.tm / β) c^{1/3} + o(c^{1/3})` and prescribed sites `xSite t c → t`
(`t ∈ D.S \ {D.tm}`), the holomorphic continuations `Gc c` of `g_c(c ξ_c(u))` satisfy:
1. near each `t ∈ D.S`, for small `r > 0`, eventually `Gc c` has a unique zero in `ball (t : ℂ) r`,
   which is simple and real;
2. near each later zero `z₀` of `airyPQN D.P D.Q` (`z₀.re ∉ D.S`), for small `r > 0`, eventually
   `Gc c` has total zero count `2` in `ball z₀ r`, consisting either of a unique real double zero
   or of a conjugate pair `{w, conj w}` of simple nonreal zeros;
3. off any open neighborhood `W` of the zeros of `D.G` in a compact `K ⊂ ℂ`, eventually `Gc c`
   has no zeros in `K \ W`. -/
theorem ft_C5d_zeros (D : ShellHBData) {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hmeas : FoldTipMeasurable S) (hH1 : FTH1 S) (hH4a : FTH4a S ch c0 a0 N0 q ς δ)
    {T : ℝ → ℝ} {g : ℝ → S.Comp} (xSite : D.S → ℝ → ℝ)
    (hfeas : ∀ᶠ c in atTop, S.feasible c (T c) (g c))
    (hT_lim : Tendsto (fun c => (T c - S.scale.slope * c) / c ^ (1 / 3 : ℝ)) atTop
      (𝓝 (-D.tm / S.scale.beta)))
    (hxSite : ∀ t : D.S, (t : ℝ) ≠ D.tm → ∀ᶠ c in atTop,
      0 < xSite t c ∧ |xSite t c / c - S.scale.slope| < ch.r0 ∧ 0 ≤ S.ev (g c) (xSite t c))
    (hxSite_lim : ∀ t : D.S, (t : ℝ) ≠ D.tm →
      Tendsto (fun c => (ch.uc c ((xSite t c / c : ℝ) : ℂ)).re) atTop (𝓝 (t : ℝ))) :
    ∃ Gc : ℝ → ℂ → ℂ,
      (∀ K : Set ℂ, IsCompact K → ∀ᶠ c in atTop,
        AnalyticOnNhd ℂ (Gc c) K ∧
        ∀ u : ℝ, (u : ℂ) ∈ K → Gc c (u : ℂ) = ((S.ev (g c) (c * (ch.xic c (u : ℂ)).re) : ℝ) : ℂ)) ∧
      (∀ t ∈ D.S, ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ c in atTop,
        ∃ x : ℝ, |x - t| < r ∧ Gc c (x : ℂ) = 0 ∧ analyticOrderNatAt (Gc c) (x : ℂ) = 1 ∧
          ∀ z ∈ ball (t : ℂ) r, Gc c z = 0 → z = (x : ℂ)) ∧
      (∀ z₀ : ℂ, airyPQN D.P D.Q z₀ = 0 → z₀.re ∉ D.S →
        ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ c in atTop,
          zeroCount (Gc c) z₀ r = 2 ∧
          ((∃ x : ℝ, |x - z₀.re| < r ∧ Gc c (x : ℂ) = 0 ∧ analyticOrderNatAt (Gc c) (x : ℂ) = 2 ∧
              ∀ z ∈ ball z₀ r, Gc c z = 0 → z = (x : ℂ)) ∨
           (∃ w : ℂ, w ∈ ball z₀ r ∧ 0 < w.im ∧ Gc c w = 0 ∧ Gc c (starRingEnd ℂ w) = 0 ∧
              analyticOrderNatAt (Gc c) w = 1 ∧ analyticOrderNatAt (Gc c) (starRingEnd ℂ w) = 1 ∧
              ∀ z ∈ ball z₀ r, Gc c z = 0 → z = w ∨ z = starRingEnd ℂ w))) ∧
      (∀ K W : Set ℂ, IsCompact K → IsOpen W → (∀ z ∈ K, D.G z = 0 → z ∈ W) →
        ∀ᶠ c in atTop, ∀ z ∈ K \ W, Gc c z ≠ 0) := by
  classical
  have hH2 := hH4a.hol.toFTH2
  have htm_neg : D.tm < 0 := D.tm_le_airyZero_one.trans_lt (airyZero_neg 1)
  let K0 : ℝ := -D.tm / S.scale.beta + 1
  have hK0_pos : 0 < K0 := by
    have h1 : 0 < -D.tm := neg_pos.mpr htm_neg
    have h2 := S.scale.beta_pos
    dsimp only [K0]; positivity
  obtain ⟨C0, hC0, hEnv_hol⟩ := hH4a.hol.envelope K0 hK0_pos
  have hbelow : ∀ᶠ c in atTop, S.Below c K0 (g c) := by
    filter_upwards [hfeas, eventually_gt_atTop (0 : ℝ),
      hT_lim.eventually (Iio_mem_nhds (by dsimp only [K0]; linarith only [] : -D.tm / S.scale.beta < K0))] with c hc hc_pos hT
    have hc13 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
    exact ⟨T c, by linarith only [(div_lt_iff₀ hc13).mp hT], hc⟩
  have hex_Ψh : ∀ c : ℝ, ∃ Ψh : ℂ → ℂ,
      (c0 ≤ c → S.Below c K0 (g c) →
        AnalyticOnNhd ℂ Ψh (closedBall (0 : ℂ) (discRadius a0 c)) ∧
        (∀ u : ℝ, |u| ≤ discRadius a0 c →
          (Ψh (u : ℂ)).im = 0 ∧ ch.PsiT S c (g c) u = (Ψh (u : ℂ)).re) ∧
        ∀ u ∈ closedBall (0 : ℂ) (discRadius a0 c), ¬ (u.im = 0 ∧ u.re ≤ 0) →
          ‖Ψh u‖ ≤ C0 * airyEnv u * Real.exp (ς c * (u ^ (1 / 2 : ℂ)).re) *
            (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q)) := by
    intro c
    by_cases h : c0 ≤ c ∧ S.Below c K0 (g c)
    · obtain ⟨Ψh, han, hreal, hbd⟩ := hEnv_hol c h.1 (g c) h.2
      exact ⟨Ψh, fun _ _ => ⟨han, fun u hu => ⟨(hreal u hu).1, sub_eq_zero.mp (abs_nonpos_iff.mp (hreal u hu).2)⟩, hbd⟩⟩
    · exact ⟨fun _ => 0, fun hc hb => absurd ⟨hc, hb⟩ h⟩
  choose Ψh hΨh using hex_Ψh
  have hΨ_hol_ev : ∀ᶠ c in atTop, AnalyticOnNhd ℂ (Ψh c) (closedBall (0 : ℂ) (discRadius a0 c)) := by
    filter_upwards [eventually_ge_atTop c0, hbelow] with c hc hb; exact (hΨh c hc hb).1
  have hΨ_real_ev : ∀ᶠ c in atTop, ∀ u : ℝ, |u| ≤ discRadius a0 c →
      (Ψh c (u : ℂ)).im = 0 ∧ |ch.PsiT S c (g c) u - (Ψh c (u : ℂ)).re| ≤ C0 * Real.exp (-1 * c) := by
    filter_upwards [eventually_ge_atTop c0, hbelow] with c hc hb u hu
    refine ⟨((hΨh c hc hb).2.1 u hu).1, ?_⟩
    rw [((hΨh c hc hb).2.1 u hu).2, sub_self, abs_zero]
    positivity
  have hΨ_bd_ev : ∀ᶠ c in atTop, ∀ u ∈ closedBall (0 : ℂ) (discRadius a0 c),
      ¬ (u.im = 0 ∧ u.re ≤ 0) →
      ‖Ψh c u‖ ≤ C0 * airyEnv u * Real.exp (ς c * (u ^ (1 / 2 : ℂ)).re) *
        (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q) := by
    filter_upwards [eventually_ge_atTop c0, hbelow] with c hc hb; exact (hΨh c hc hb).2.2
  have hlim_Ψh : TendstoLocallyUniformlyOn Ψh
      (fun z => D.G z / ((∫ x : ℝ, ‖D.G (x : ℂ)‖ : ℝ) : ℂ)) atTop univ :=
    (ft_C5d_qual D hmeas hH1 hH2 hK0_pos hC0 one_pos le_rfl
      (fun c hc g' hg' => (hEnv_hol c hc g' hg').mono_rem ch (by positivity))
      xSite hfeas hT_lim hxSite hxSite_lim hΨ_hol_ev hΨ_real_ev hΨ_bd_ev).1
  let Gc : ℝ → ℂ → ℂ := fun c u => -((S.M c (g c) : ℝ) : ℂ) * Ψh c u / ch.W S c u
  have hdisc_top : Tendsto (fun c => discRadius a0 c) atTop atTop := by
    unfold discRadius
    exact (tendsto_pow_atTop two_ne_zero).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_atTop hH4a.hol.a0_pos)
  obtain ⟨a0', C_asym, ha0'_pos, _, hC_asym_nn, hsub', hinv'⟩ := ch.exists_shrunk_a0 hH4a.hol.a0_pos
  have hdisc'_top : Tendsto (fun c => discRadius a0' c) atTop atTop := by
    unfold discRadius
    exact (tendsto_pow_atTop two_ne_zero).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_atTop ha0'_pos)
  have hGc_props : ∀ K : Set ℂ, IsCompact K → ∀ᶠ c in atTop,
      K ⊆ ball (0 : ℂ) (discRadius a0 c) ∧
      AnalyticOnNhd ℂ (Ψh c) (closedBall (0 : ℂ) (discRadius a0 c)) ∧
      (∀ u : ℝ, |u| ≤ discRadius a0 c →
        (Ψh c (u : ℂ)).im = 0 ∧ ch.PsiT S c (g c) u = (Ψh c (u : ℂ)).re) ∧
      AnalyticOnNhd ℂ (Gc c) K ∧
      (∀ u ∈ K, (Gc c u = 0 ↔ Ψh c u = 0)) ∧
      (∀ u ∈ K, analyticOrderNatAt (Gc c) u = analyticOrderNatAt (Ψh c) u) ∧
      (∀ u : ℝ, (u : ℂ) ∈ K → Gc c (u : ℂ) = ((S.ev (g c) (c * (ch.xic c (u : ℂ)).re) : ℝ) : ℂ)) ∧
      (∀ u : ℝ, (u : ℂ) ∈ K → 0 < (ch.xic c (u : ℂ)).re) := by
    intro K hKc
    obtain ⟨R_K, hRK⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    have hK_sub_ball : K ⊆ ball (0 : ℂ) (max R_K 0 + 1) :=
      hRK.trans (closedBall_subset_ball (by linarith only [le_max_left R_K 0]))
    have hxi_pos_K : ∀ᶠ c in atTop, ∀ u : ℝ, (u : ℂ) ∈ K → 0 < (ch.xic c (u : ℂ)).re := by
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        hdisc'_top.eventually (eventually_ge_atTop (max R_K 0 + 2))] with c hc1 hdk u huK
      have hu_lt : |u| ≤ max R_K 0 + 1 := by
        have := mem_ball_zero_iff.mp (hK_sub_ball huK)
        rw [Complex.norm_real, Real.norm_eq_abs] at this; exact this.le
      have h1 := (ch.xic_asymp_bound (by linarith only [hc1]) hC_asym_nn hsub' hinv' u
        (by linarith only [hu_lt, hdk])).1
      nlinarith only [h1, hc1, S.scale.slope_pos]
    filter_upwards [hH4a.W_holomorphic_zerofree K hKc,
      eventually_ge_atTop (max c0 (max S.cMin 1)), hfeas, hbelow, hxi_pos_K] with c
        ⟨hK_ball, hW_an, hW_ne⟩ hck hc_feas hc_below hxi_c
    have hc0 : c0 ≤ c := (le_max_left _ _).trans hck
    have hcMin : S.cMin ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hck
    have hc_pos : 0 < c := lt_of_lt_of_le one_pos (((le_max_right _ _).trans (le_max_right _ _)).trans hck)
    obtain ⟨hΨ_an, hΨ_real, _⟩ := hΨh c hc0 hc_below
    have hM_pos : 0 < S.M c (g c) := S.normPos c hcMin (T c) (g c) hc_feas
    have hGc_an : AnalyticOnNhd ℂ (Gc c) K := fun u hu => by
      dsimp only [Gc]
      exact (analyticAt_const.mul (hΨ_an u (ball_subset_closedBall (hK_ball hu)))).div (hW_an u hu) (hW_ne u hu)
    have hfac_ne : ∀ u ∈ K, -((S.M c (g c) : ℝ) : ℂ) / ch.W S c u ≠ 0 := fun u hu =>
      div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hM_pos.ne')) (hW_ne u hu)
    have hGc_eq_mul : ∀ u, Gc c u = (-((S.M c (g c) : ℝ) : ℂ) / ch.W S c u) * Ψh c u := fun u => by
      dsimp only [Gc]; ring
    refine ⟨hK_ball, hΨ_an, hΨ_real, hGc_an,
      fun u hu => by rw [hGc_eq_mul u, mul_eq_zero, or_iff_right (hfac_ne u hu)],
      fun u hu => ?_, fun u huK => ?_, hxi_c⟩
    · have hfac_an : AnalyticAt ℂ (fun v => -((S.M c (g c) : ℝ) : ℂ) / ch.W S c v) u :=
        analyticAt_const.div (hW_an u hu) (hW_ne u hu)
      have hord_fac : analyticOrderAt (fun v => -((S.M c (g c) : ℝ) : ℂ) / ch.W S c v) u = 0 :=
        hfac_an.analyticOrderAt_eq_zero.mpr (hfac_ne u hu)
      have hord_eq : analyticOrderAt (Gc c) u = analyticOrderAt (Ψh c) u := by
        rw [show Gc c = (fun v => -((S.M c (g c) : ℝ) : ℂ) / ch.W S c v) * Ψh c from funext hGc_eq_mul,
          analyticOrderAt_mul hfac_an (hΨ_an u (ball_subset_closedBall (hK_ball hu))), hord_fac, zero_add]
      simp [analyticOrderNatAt, hord_eq]
    · have hu_disc : |u| ≤ discRadius a0 c := by
        have := mem_ball_zero_iff.mp (hK_ball huK)
        rw [Complex.norm_real, Real.norm_eq_abs] at this; exact this.le
      exact ft_holo_continuation_eq_ev hcMin hc_pos (hH4a.hol.disc c hc0)
        hc_feas hΨ_real hu_disc (hxi_c u huK)
  let f_lim : ℂ → ℂ := fun z => D.G z / ((∫ x : ℝ, ‖D.G (x : ℂ)‖ : ℝ) : ℂ)
  have hnorm_pos : 0 < ∫ x : ℝ, ‖D.G (x : ℂ)‖ := shellHBData_norm_integral_pos D
  have hnorm_ne : ((∫ x : ℝ, ‖D.G (x : ℂ)‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  have hf_diff : Differentiable ℂ f_lim := D.G_diff.div_const _
  have hf_zero_iff : ∀ z : ℂ, f_lim z = 0 ↔ D.G z = 0 := fun z => by
    dsimp only [f_lim]; exact div_eq_zero_iff.trans (or_iff_left hnorm_ne)
  have hf_order : ∀ z : ℂ, analyticOrderNatAt f_lim z = analyticOrderNatAt D.G z := fun z => by
    have hfun : f_lim = (fun _ : ℂ => ((∫ x : ℝ, ‖D.G (x : ℂ)‖ : ℝ) : ℂ)⁻¹) * D.G := by
      ext u; dsimp only [f_lim, Pi.mul_apply]; ring
    have h1 : analyticOrderAt f_lim z = analyticOrderAt D.G z := by
      rw [hfun, analyticOrderAt_mul analyticAt_const (D.G_diff.analyticAt z),
        analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero hnorm_ne), zero_add]
    simp [analyticOrderNatAt, h1]
  have hf_nz : ∀ z : ℂ, ¬ ∀ᶠ w in 𝓝 z, f_lim w = 0 := fun z h => by
    have h0 := (hf_diff.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ z) h
    have hG0 : ∀ w, D.G w = 0 := fun w => (hf_zero_iff w).mp (h0 (mem_univ w))
    have htm_ord := shellHBData_G_orderNat D (D.tm : ℂ)
    have htop : analyticOrderAt D.G (D.tm : ℂ) = ⊤ :=
      analyticOrderAt_eq_top.mpr (Eventually.of_forall hG0)
    simp [analyticOrderNatAt, htop, D.S_zero D.tm_mem, D.tm_mem] at htm_ord
  refine ⟨Gc, ?_, ?_, ?_, ?_⟩
  · intro K hKc
    filter_upwards [hGc_props K hKc] with c ⟨_, _, _, hGc_an, _, _, hGc_ev, _⟩
    exact ⟨hGc_an, hGc_ev⟩
  · intro t htS
    obtain ⟨ρ, hρ, _, hρne⟩ := exists_punctured_disc hf_diff.differentiableOn isOpen_univ (mem_univ (t : ℂ)) (hf_nz (t : ℂ))
    refine ⟨ρ / 2, by positivity, fun r hr hrle => ?_⟩
    have hrρ : r < ρ := by linarith only [hrle, hρ]
    have hsph : ∀ z ∈ sphere (t : ℂ) r, f_lim z ≠ 0 := fun z hz =>
      hρne z (by rw [mem_sphere.mp hz]; exact hr) (by rw [mem_sphere.mp hz]; exact hrρ)
    have hord1 : analyticOrderNatAt f_lim (t : ℂ) = 1 := by
      rw [hf_order, shellHBData_G_orderNat]; simp [D.S_zero htS, htS]
    have hcnt_f : zeroCount f_lim (t : ℂ) r = 1 := by
      rw [zeroCount_eq_orderNat (hf_diff.differentiableOn.mono (subset_univ _)) hr hrρ hrρ hρne, hord1]
    have hΨ_diff_U : ∀ᶠ c in atTop, DifferentiableOn ℂ (Ψh c) (ball (t : ℂ) ρ) := by
      filter_upwards [hGc_props (closedBall (t : ℂ) ρ) (isCompact_closedBall _ _)] with c ⟨hball, hΨ_an, _⟩
      exact (hΨ_an.differentiableOn).mono (ball_subset_closedBall.trans (hball.trans ball_subset_closedBall))
    have hhurw := hurwitz_zeroCount isOpen_ball (hlim_Ψh.mono (subset_univ _)) hΨ_diff_U
      hf_diff.differentiableOn hr hrρ Subset.rfl hsph
    filter_upwards [hhurw, hΨ_diff_U, hGc_props (closedBall (t : ℂ) ρ) (isCompact_closedBall _ _),
      hdisc_top.eventually (eventually_gt_atTop (0 : ℝ))] with c ⟨hsph_c, hcnt_c⟩ hdiff_c
        ⟨hball_c, hΨ_an_c, hΨ_real_c, _, hzero_eq, hord_eq, _, _⟩ hd_pos
    have hsym_c : ∀ z ∈ ball (t : ℂ) r, Ψh c (starRingEnd ℂ z) = starRingEnd ℂ (Ψh c z) := fun z hz =>
      schwarz_reflection_ball hd_pos (hΨ_an_c.mono ball_subset_closedBall)
        (fun x hx => (hΨ_real_c x hx.le).1) z (hball_c (ball_subset_closedBall (ball_subset_ball hrρ.le hz)))
    obtain ⟨x, hx_lt, hΨx, hordx, huniq⟩ := zeroCount_one_real_simple hr hrρ hdiff_c hsph_c hsym_c (hcnt_c.trans hcnt_f)
    have hx_mem : (x : ℂ) ∈ closedBall (t : ℂ) ρ := by
      rw [mem_closedBall, dist_eq_norm, show (x : ℂ) - (t : ℂ) = ((x - t : ℝ) : ℂ) by simp,
        Complex.norm_real, Real.norm_eq_abs]; linarith only [hx_lt, hrρ]
    refine ⟨x, hx_lt, (hzero_eq (x : ℂ) hx_mem).mpr hΨx, by rw [hord_eq (x : ℂ) hx_mem, hordx],
      fun z hz hGcz => huniq z hz ((hzero_eq z (ball_subset_closedBall (ball_subset_ball hrρ.le hz))).mp hGcz)⟩
  · intro z₀ hN0 hzS
    have hzr := airyPQ_zero_eq_ofReal D.hHB hN0
    have hlt_tm : z₀.re < D.tm := D.S_top z₀.re (hzr ▸ hN0) hzS D.tm D.tm_mem
    obtain ⟨ρ, hρ, _, hρne⟩ := exists_punctured_disc hf_diff.differentiableOn isOpen_univ (mem_univ z₀) (hf_nz z₀)
    let r₀ : ℝ := min (ρ / 2) ((D.tm - z₀.re) / 2)
    have hr₀ : 0 < r₀ := lt_min (by positivity) (by linarith only [hlt_tm])
    refine ⟨r₀, hr₀, fun r hr hrle => ?_⟩
    have hrρ : r < ρ := lt_of_le_of_lt (hrle.trans (min_le_left _ _)) (by linarith only [hρ])
    have hr_tm : z₀.re + r ≤ D.tm - (D.tm - z₀.re) / 2 := by
      have := hrle.trans (min_le_right _ _); linarith only [this]
    have hsph : ∀ z ∈ sphere z₀ r, f_lim z ≠ 0 := fun z hz =>
      hρne z (by rw [mem_sphere.mp hz]; exact hr) (by rw [mem_sphere.mp hz]; exact hrρ)
    have hord2 : analyticOrderNatAt f_lim z₀ = 2 := by
      rw [hf_order, shellHBData_G_orderNat]; simp [hN0, hzS]
    have hcnt_f : zeroCount f_lim z₀ r = 2 := by
      rw [zeroCount_eq_orderNat (hf_diff.differentiableOn.mono (subset_univ _)) hr hrρ hrρ hρne, hord2]
    have hΨ_diff_U : ∀ᶠ c in atTop, DifferentiableOn ℂ (Ψh c) (ball z₀ ρ) := by
      filter_upwards [hGc_props (closedBall z₀ ρ) (isCompact_closedBall _ _)] with c ⟨hball, hΨ_an, _⟩
      exact (hΨ_an.differentiableOn).mono (ball_subset_closedBall.trans (hball.trans ball_subset_closedBall))
    have hhurw := hurwitz_zeroCount isOpen_ball (hlim_Ψh.mono (subset_univ _)) hΨ_diff_U
      hf_diff.differentiableOn hr hrρ Subset.rfl hsph
    have hΨ_nn_real : ∀ᶠ c in atTop, ∀ x : ℝ, |x - z₀.re| < r → 0 ≤ (Ψh c (x : ℂ)).re := by
      let δ_gap : ℝ := (D.tm - z₀.re) / (4 * S.scale.beta)
      have hδ_gap : 0 < δ_gap := div_pos (by linarith only [hlt_tm]) (by have := S.scale.beta_pos; positivity)
      let M_x : ℝ := |z₀.re| + r
      have herr_lim : Tendsto (fun c : ℝ => C_asym * M_x ^ 2 * c ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul (C_asym * M_x ^ 2)
      filter_upwards [hfeas, hT_lim.eventually (Iio_mem_nhds (by linarith only [hδ_gap] : -D.tm / S.scale.beta < -D.tm / S.scale.beta + δ_gap)),
        eventually_ge_atTop (max c0 (max S.cMin 1)),
        hdisc'_top.eventually (eventually_ge_atTop (M_x + 1)),
        herr_lim.eventually (Iio_mem_nhds hδ_gap),
        hGc_props (closedBall z₀ ρ) (isCompact_closedBall _ _)] with c hc_feas hTc hck hdk' herr ⟨hball_c, _, hΨ_real_c, _, _, _, _, hxi_c⟩ x hx
      have hcMin : S.cMin ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hck
      have hc1 : 1 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hck
      have hc_pos : 0 < c := by linarith only [hc1]
      have hx_ball : (x : ℂ) ∈ closedBall z₀ ρ := by
        rw [mem_closedBall, dist_eq_norm, hzr, show (x : ℂ) - (z₀.re : ℂ) = ((x - z₀.re : ℝ) : ℂ) by simp,
          Complex.norm_real, Real.norm_eq_abs]; linarith only [hx, hrρ]
      have hx_disc : |x| ≤ discRadius a0 c := by
        have := mem_ball_zero_iff.mp (hball_c hx_ball)
        rw [Complex.norm_real, Real.norm_eq_abs] at this; exact this.le
      have hx_le_Mx : |x| ≤ M_x := by
        have h1 : |x| ≤ |x - z₀.re| + |z₀.re| := by simpa [sub_add_cancel] using abs_add_le (x - z₀.re) z₀.re
        dsimp only [M_x]; linarith only [h1, hx]
      have hbd := (ch.xic_asymp_bound hc_pos hC_asym_nn hsub' hinv' x (by linarith only [hx_le_Mx, hdk'])).2
      have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
      have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
      have hTc' : T c ≤ S.scale.slope * c - (D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) + δ_gap * c ^ (1 / 3 : ℝ) := by
        have h1 := (div_lt_iff₀ hc13_pos).mp hTc
        have heq : (-D.tm / S.scale.beta + δ_gap) * c ^ (1 / 3 : ℝ) =
            -(D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) + δ_gap * c ^ (1 / 3 : ℝ) := by ring
        linarith only [h1, heq]
      have hcx_lb : T c ≤ c * (ch.xic c (x : ℂ)).re := by
        have h1 := (abs_le.mp hbd).1
        have hsq : x ^ 2 ≤ M_x ^ 2 := by
          have hMx_nn : 0 ≤ M_x := by dsimp only [M_x]; positivity
          nlinarith only [abs_le.mp hx_le_Mx, hMx_nn]
        have halg2 : C_asym * c ^ (-(1 / 3 : ℝ)) * x ^ 2 ≤ δ_gap * c ^ (1 / 3 : ℝ) := by
          have hstep2 : C_asym * c ^ (-(1 / 3 : ℝ)) * x ^ 2 = (C_asym * x ^ 2 * c ^ (-(2 / 3 : ℝ))) * c ^ (1 / 3 : ℝ) := by
            have hpow : c ^ (-(2 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = c ^ (-(1 / 3 : ℝ)) := by
              rw [← Real.rpow_add hc_pos]; norm_num
            rw [← hpow]; ring
          rw [hstep2]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC_asym_nn) (by positivity)).trans herr.le)
            hc13_pos.le
        have hx_gap : 2 * δ_gap ≤ (D.tm - x) / S.scale.beta := by
          have hx_ub : x ≤ D.tm - (D.tm - z₀.re) / 2 := by linarith only [(abs_lt.mp hx).2, hr_tm]
          dsimp only [δ_gap]
          rw [show 2 * ((D.tm - z₀.re) / (4 * S.scale.beta)) = ((D.tm - z₀.re) / 2) / S.scale.beta by ring]
          exact div_le_div_of_nonneg_right (by linarith only [hx_ub]) S.scale.beta_pos.le
        have hgap_mul : 2 * δ_gap * c ^ (1 / 3 : ℝ) ≤
            (D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) - (x / S.scale.beta) * c ^ (1 / 3 : ℝ) := by
          have := mul_le_mul_of_nonneg_right hx_gap hc13_pos.le
          linarith only [this, show (D.tm - x) / S.scale.beta * c ^ (1 / 3 : ℝ) =
            (D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) - (x / S.scale.beta) * c ^ (1 / 3 : ℝ) by ring]
        linarith only [h1, halg2, hTc', hgap_mul]
      have hev_nn : 0 ≤ S.ev (g c) (c * (ch.xic c (x : ℂ)).re) :=
        S.feasible_nonneg c (T c) (g c) hc_feas _ hcx_lb
      have hcx_pos : 0 < c * (ch.xic c (x : ℂ)).re := mul_pos hc_pos (hxi_c x hx_ball)
      rw [← (hΨ_real_c x hx_disc).2]
      unfold FTChart.PsiT FoldTipSetting.Psi
      have hrho_nn : 0 ≤ S.rho c (c * (ch.xic c (x : ℂ)).re) := (S.rho_pos c hcMin _ hcx_pos).le
      have hM_pos : 0 < S.M c (g c) := S.normPos c hcMin (T c) (g c) hc_feas
      positivity
    filter_upwards [hhurw, hΨ_diff_U, hGc_props (closedBall z₀ ρ) (isCompact_closedBall _ _),
      hdisc_top.eventually (eventually_gt_atTop (0 : ℝ)), hΨ_nn_real] with c ⟨hsph_c, hcnt_c⟩ hdiff_c
        ⟨hball_c, hΨ_an_c, hΨ_real_c, _, hzero_eq, hord_eq, _, _⟩ hd_pos hnn_c
    have hcnt_Ψ : zeroCount (Ψh c) z₀ r = 2 := hcnt_c.trans hcnt_f
    have hcnt_Gc : zeroCount (Gc c) z₀ r = 2 := by
      rw [← hcnt_Ψ]; unfold zeroCount
      exact finsum_mem_congr rfl fun z hz => hord_eq z (ball_subset_closedBall (ball_subset_ball hrρ.le hz))
    have hsym_c : ∀ z ∈ ball (z₀.re : ℂ) r, Ψh c (starRingEnd ℂ z) = starRingEnd ℂ (Ψh c z) := fun z hz =>
      schwarz_reflection_ball hd_pos (hΨ_an_c.mono ball_subset_closedBall)
        (fun x hx => (hΨ_real_c x hx.le).1) z (hball_c (ball_subset_closedBall (ball_subset_ball hrρ.le (hzr.symm ▸ hz))))
    have hdich := zeroCount_two_dichotomy hr hrρ (hzr ▸ hdiff_c) (hzr ▸ hsph_c) hsym_c hnn_c (hzr ▸ hcnt_Ψ)
    refine ⟨hcnt_Gc, ?_⟩
    rcases hdich with ⟨x, hx_lt, hΨx, hordx, huniq⟩ | ⟨w, hw_ball, hw_im, hΨw, hΨwc, hordw, hordwc, huniq⟩
    · left
      have hx_mem : (x : ℂ) ∈ closedBall z₀ ρ := by
        rw [mem_closedBall, dist_eq_norm, hzr, show (x : ℂ) - (z₀.re : ℂ) = ((x - z₀.re : ℝ) : ℂ) by simp,
          Complex.norm_real, Real.norm_eq_abs]; linarith only [hx_lt, hrρ]
      refine ⟨x, hx_lt, (hzero_eq (x : ℂ) hx_mem).mpr hΨx, by rw [hord_eq (x : ℂ) hx_mem, hordx],
        fun z hz hGcz => huniq z (hzr ▸ hz) ((hzero_eq z (ball_subset_closedBall (ball_subset_ball hrρ.le hz))).mp hGcz)⟩
    · right
      have hw_ball' : w ∈ ball z₀ r := hzr.symm ▸ hw_ball
      have hwc_ball' : starRingEnd ℂ w ∈ ball z₀ r := by
        rw [mem_ball, dist_eq_norm, hzr] at hw_ball' ⊢
        rw [show starRingEnd ℂ w - (z₀.re : ℂ) = starRingEnd ℂ (w - (z₀.re : ℂ)) by simp, Complex.norm_conj]
        exact hw_ball'
      have hw_mem : w ∈ closedBall z₀ ρ := ball_subset_closedBall (ball_subset_ball hrρ.le hw_ball')
      have hwc_mem : starRingEnd ℂ w ∈ closedBall z₀ ρ := ball_subset_closedBall (ball_subset_ball hrρ.le hwc_ball')
      refine ⟨w, hw_ball', hw_im, (hzero_eq w hw_mem).mpr hΨw, (hzero_eq _ hwc_mem).mpr hΨwc,
        by rw [hord_eq w hw_mem, hordw], by rw [hord_eq _ hwc_mem, hordwc],
        fun z hz hGcz => huniq z (hzr ▸ hz) ((hzero_eq z (ball_subset_closedBall (ball_subset_ball hrρ.le hz))).mp hGcz)⟩
  · intro K W hKc hW hzeros
    obtain ⟨R_K, hRK⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    let U : Set ℂ := ball (0 : ℂ) (max R_K 0 + 1)
    have hKU : K ⊆ U := hRK.trans (closedBall_subset_ball (by linarith only [le_max_left R_K 0]))
    have hΨ_cont_U : ∀ᶠ c in atTop, ContinuousOn (Ψh c) U := by
      filter_upwards [hGc_props (closedBall (0 : ℂ) (max R_K 0 + 1)) (isCompact_closedBall _ _)] with c ⟨hball, hΨ_an, _⟩
      exact hΨ_an.continuousOn.mono (ball_subset_closedBall.trans (hball.trans ball_subset_closedBall))
    have hoff := hurwitz_no_zeros_off isOpen_ball (hlim_Ψh.mono (subset_univ U)) hΨ_cont_U hKc hKU hW
      (fun z hzK hf0 => hzeros z hzK ((hf_zero_iff z).mp hf0))
    filter_upwards [hoff, hGc_props K hKc] with c hc ⟨_, _, _, _, hzero_eq, _, _, _⟩ z hzKW
    exact mt (hzero_eq z hzKW.1).mp (hc z hzKW)

/-- **Conclusion `(C5b)` (`ft:C5b`)**: zero-pattern rigidity at the Airy level `D = ShellHBData.airy`
under `FoldTipMeasurable`, `FTH1`, and `FTH4a`. Near `a₁` there is a unique simple real zero, near
each `a_n` (`n ≥ 2`) there is a double real zero or a conjugate pair of simple nonreal zeros, and
there are no other zeros on compact sets. -/
theorem ft_C5b {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hmeas : FoldTipMeasurable S) (hH1 : FTH1 S) (hH4a : FTH4a S ch c0 a0 N0 q ς δ)
    {T : ℝ → ℝ} {g : ℝ → S.Comp}
    (hfeas : ∀ᶠ c in atTop, S.feasible c (T c) (g c))
    (hT_lim : Tendsto (fun c => (T c - S.scale.slope * c) / c ^ (1 / 3 : ℝ)) atTop
      (𝓝 S.scale.A)) :
    ∃ Gc : ℝ → ℂ → ℂ,
      (∀ K : Set ℂ, IsCompact K → ∀ᶠ c in atTop,
        AnalyticOnNhd ℂ (Gc c) K ∧
        ∀ u : ℝ, (u : ℂ) ∈ K → Gc c (u : ℂ) = ((S.ev (g c) (c * (ch.xic c (u : ℂ)).re) : ℝ) : ℂ)) ∧
      (∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ c in atTop,
        ∃ x : ℝ, |x - airyZero 1| < r ∧ Gc c (x : ℂ) = 0 ∧ analyticOrderNatAt (Gc c) (x : ℂ) = 1 ∧
          ∀ z ∈ ball (airyZero 1 : ℂ) r, Gc c z = 0 → z = (x : ℂ)) ∧
      (∀ n : ℕ, 2 ≤ n →
        ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ c in atTop,
          zeroCount (Gc c) (airyZero n : ℂ) r = 2 ∧
          ((∃ x : ℝ, |x - airyZero n| < r ∧ Gc c (x : ℂ) = 0 ∧ analyticOrderNatAt (Gc c) (x : ℂ) = 2 ∧
              ∀ z ∈ ball (airyZero n : ℂ) r, Gc c z = 0 → z = (x : ℂ)) ∨
           (∃ w : ℂ, w ∈ ball (airyZero n : ℂ) r ∧ 0 < w.im ∧ Gc c w = 0 ∧ Gc c (starRingEnd ℂ w) = 0 ∧
              analyticOrderNatAt (Gc c) w = 1 ∧ analyticOrderNatAt (Gc c) (starRingEnd ℂ w) = 1 ∧
              ∀ z ∈ ball (airyZero n : ℂ) r, Gc c z = 0 → z = w ∨ z = starRingEnd ℂ w))) ∧
      (∀ K W : Set ℂ, IsCompact K → IsOpen W → (∀ z ∈ K, airyAiC z = 0 → z ∈ W) →
        ∀ᶠ c in atTop, ∀ z ∈ K \ W, Gc c z ≠ 0) := by
  have hA_eq : -ShellHBData.airy.tm / S.scale.beta = S.scale.A := by
    unfold FoldTipScale.A
    change -(airyZero 1) / S.scale.beta = |airyZero 1| / S.scale.beta
    rw [abs_of_neg (airyZero_neg 1)]
  have hxSite : ∀ t : ShellHBData.airy.S, (t : ℝ) ≠ ShellHBData.airy.tm → ∀ᶠ c in atTop,
      0 < (0 : ℝ) ∧ |(0 : ℝ) / c - S.scale.slope| < ch.r0 ∧ 0 ≤ S.ev (g c) 0 := by
    intro ⟨t, ht⟩ hne
    have hteq : t = airyZero 1 := by simpa [ShellHBData.airy] using ht
    exact absurd hteq hne
  have hxSite_lim : ∀ t : ShellHBData.airy.S, (t : ℝ) ≠ ShellHBData.airy.tm →
      Tendsto (fun c => (ch.uc c (((0 : ℝ) / c : ℝ) : ℂ)).re) atTop (𝓝 (t : ℝ)) := by
    intro ⟨t, ht⟩ hne
    have hteq : t = airyZero 1 := by simpa [ShellHBData.airy] using ht
    exact absurd hteq hne
  obtain ⟨Gc, h0, h1, h2, h3⟩ := ft_C5d_zeros ShellHBData.airy hmeas hH1 hH4a (fun _ _ => 0)
    hfeas (hA_eq.symm ▸ hT_lim) hxSite hxSite_lim
  refine ⟨Gc, h0, h1 (airyZero 1) (by change airyZero 1 ∈ ({airyZero 1} : Finset ℝ); simp),
    fun n hn => ?_, fun K W hKc hW hz => h3 K W hKc hW fun z hzK hG0 => hz z hzK ?_⟩
  · have hN0 : airyPQN ShellHBData.airy.P ShellHBData.airy.Q (airyZero n : ℂ) = 0 := by
      change airyPQN 1 0 (airyZero n : ℂ) = 0
      unfold airyPQN airyPQc; simp [airyAiC_airyZero]
    have hnotS : (airyZero n : ℂ).re ∉ ShellHBData.airy.S := by
      change airyZero n ∉ ({airyZero 1} : Finset ℝ)
      rw [Finset.mem_singleton]
      exact (airyZero_lt_of_lt le_rfl (by omega : 1 < n)).ne
    simpa only [Complex.ofReal_re] using h2 (airyZero n : ℂ) hN0 hnotS
  · have hN0 := (shellHBData_G_zero_iff ShellHBData.airy z).mp hG0
    change airyPQN 1 0 z = 0 at hN0
    unfold airyPQN airyPQc at hN0
    simpa using hN0

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.shellHBData_G_orderNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.shellHBData_G_orderNat

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.shellHBData_deriv_tm_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.shellHBData_deriv_tm_neg

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C5d_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C5d_zeros

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C5b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C5b

end FormalResearch.ModularBootstrap.FoldTip
