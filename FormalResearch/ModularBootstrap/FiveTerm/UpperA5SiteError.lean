module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Pi0Pointwise
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombQuad
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowShell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl4
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl5
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7NearInt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombSide
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity

/-! # A5 step (2): the site-sum error (`cts:upper-vac`, `ctu:upper-transfer`)

The difference between the actual weighted site sum `∑_{2 ≤ n ≤ N} w^{(D,T)}(χ̃^{(D)}_n) Π_n^{(D)}(0)`
and the model sum over `n_0 < n ≤ N` is `O(c^{-4/3} log c)`: the cells `n ≤ n_0` by the E8 mass
clause, the others by the E8 (iii) relative error against the flat size of the model sample
(`pi_model_size_bufOf`). Generalised over `(D : UpperDatum, T : TipThermalDatum D.toOuterTipDatum)`
(`site_error_coreOf`, `window_site_error_ofOf`), with the Virasoro `site_error_core` and
`window_site_error_of` re-derived from them. Class: proved. -/

@[expose] public section

open Set Filter Topology
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5SiteError

open UpperDesign OuterStrip UpperA5WindowCombQuad UpperA5WindowChart UpperA5HatChart
open UpperA5WindowDensity UpperE8 UpperE1 UpperE10 FormalResearch.Special UpperA5WindowShell
open UpperA5WindowCombSide

/-- Elementary: the cell denominator splits as `n^{2/3}/(n-n_0) ≤ 2 n^{-1/3} + [n < 2 n_0] (2 n_0)^{2/3}`. -/
lemma pw_split {n n0 : ℕ} (hn : n0 < n) :
    (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - n0) ≤
      2 * (n : ℝ) ^ (-(1 / 3) : ℝ) + if n < 2 * n0 then (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ) else 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnn : (n0 : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - n0 := by linarith
  have hneg : 0 ≤ (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hn0.le _
  have hp : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
  split_ifs with h
  · have h1 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hn0.le (by exact_mod_cast h.le) (by norm_num)
    have h2 : (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - n0) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      div_le_self hp (by linarith)
    linarith
  · have h2 : (n : ℝ) ≤ 2 * ((n : ℝ) - n0) := by
      have : (2 * n0 : ℝ) ≤ n := by exact_mod_cast (not_lt.mp h)
      linarith
    have h3 : (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (-(1 / 3) : ℝ) * n := by
      have := Real.rpow_add hn0 (-(1 / 3) : ℝ) 1
      rw [Real.rpow_one] at this
      rw [← this]; norm_num
    rw [div_le_iff₀ hd, h3]
    nlinarith only [h2, hneg, hn0]

lemma sum_third_le (n0 N : ℕ) :
    ∑ n ∈ Finset.Ioc n0 N, (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 3 / 2 * (N : ℝ) ^ (2 / 3 : ℝ) := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ =>
    Real.rpow_nonneg (Nat.cast_nonneg n) _)) (UpperE7.sum_rpow_neg_third_le N)
  intro n hn
  rw [Finset.mem_Ioc] at hn
  rw [Finset.mem_Icc]; omega

lemma sum_two_thirds_le (n0 N : ℕ) :
    ∑ n ∈ Finset.Ioc n0 N, (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ 3 * (N : ℝ) ^ (1 / 3 : ℝ) := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ =>
    Real.rpow_nonneg (Nat.cast_nonneg n) _)) (UpperE1.sum_rpow_neg_two_thirds_le N)
  intro n hn
  rw [Finset.mem_Ioc] at hn
  rw [Finset.mem_Icc]; omega

/-- `∑_{n ∈ (n_0, N]} (n^{2/3}/(n-n_0))` is `≤ 3 N^{2/3} + n_0 (2 n_0)^{2/3}`. -/
lemma sum_pw_split (n0 N : ℕ) :
    ∑ n ∈ Finset.Ioc n0 N, (2 * (n : ℝ) ^ (-(1 / 3) : ℝ) +
        if n < 2 * n0 then (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ) else 0) ≤
      3 * (N : ℝ) ^ (2 / 3 : ℝ) + n0 * (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := sum_third_le n0 N
  have h2 : ∑ n ∈ Finset.Ioc n0 N, (if n < 2 * n0 then (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ) else 0) ≤
      n0 * (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.Ioc n0 N).filter (fun n => n < 2 * n0)).card ≤ n0 := by
      refine le_trans (Finset.card_le_card (t := Finset.Ioo n0 (2 * n0)) ?_) ?_
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_Ioc] at hn
        rw [Finset.mem_Ioo]; omega
      · rw [Nat.card_Ioo]; omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.rpow_nonneg (by positivity) _)
  linarith

/-- `∑_{n ∈ (n_0,N]} n^{-2} ≤ 2`. -/
lemma sum_inv_sq_le (n0 N : ℕ) : ∑ n ∈ Finset.Ioc n0 N, (n : ℝ) ^ (-2 : ℝ) ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have h2 : ∑ n ∈ Finset.Ioc n0 N, (n : ℝ) ^ (-2 : ℝ) ≤ ∑ i ∈ Finset.Ioo 0 (N + 1), (((i : ℕ) : ℝ) ^ 2)⁻¹ := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg (s := (Finset.Ioc n0 N).image id) ?_ ?_)
    · simp
    · intro n hn
      simp only [Finset.mem_image, Finset.mem_Ioc, id] at hn
      obtain ⟨m, ⟨h1, h2⟩, rfl⟩ := hn
      rw [Finset.mem_Ioo]; omega
    · intros; positivity
  refine h2.trans (h.trans ?_)
  norm_num

/-- The explicit constant of the site error. -/
noncomputable def siteB (P : UpperParams) (Mw C5 C5' C4 Cp : ℝ) : ℝ :=
  Mw * (C4 * P.Kδ + C5 * Cp * (2 + 9 / 2 * kTip ^ (-(2 / 3) : ℝ) * P.ν0 ^ (2 / 3 : ℝ) +
      kTip ^ (-(2 / 3) : ℝ) * P.n0 * (2 * (P.n0 : ℝ)) ^ (2 / 3 : ℝ)) +
    3 * (C5 + C5') * Cp * P.ν0 ^ (1 / 3 : ℝ))

/-- **Abstract pointwise site-error core** parametric in arbitrary site masses `pi0` and model
heights `ch1` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem site_error_core_gen (P : UpperParams) {c Mw C5 C5' C4 Cp : ℝ} (hc : 1 ≤ c)
    (hMw : 0 ≤ Mw) (hC5 : 0 ≤ C5) (hC5' : 0 ≤ C5') (hCp : 0 ≤ Cp) (g pi0 ch1 : ℕ → ℝ)
    (hg : ∀ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), |g n| ≤ Mw)
    (hpos : ∀ n : ℕ, 2 ≤ n → 0 ≤ pi0 n)
    (hlow : ∑ n ∈ Finset.Icc 2 P.n0, pi0 n ≤ C4 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c)
    (hcell : ∀ n : ℕ, P.n0 < n → n ≤ Nsplit P.toCutoffParams c →
      |pi0 n - (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * ch1 n| ≤
        (C5 * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
            lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) +
          C5' * (c⁻¹ * Real.log c / (|(n : ℝ) - Nsplit P.toCutoffParams c| + 1))) *
          ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * ch1 n))
    (hmod : ∀ n : ℕ, P.n0 < n → n ≤ Nsplit P.toCutoffParams c →
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * ch1 n ≤
        Cp * (c ^ (-(4 / 3) : ℝ) * Real.log c) ∧
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * ch1 n ≤
        Cp * (c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ))) :
    |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), g n * pi0 n -
      ∑ n ∈ Finset.Ioc P.n0 (Nsplit P.toCutoffParams c), g n *
        ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
          ch1 n)| ≤ siteB P Mw C5 C5' C4 Cp * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  have hc0 : 0 < c := by linarith
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc
  have hν := P.ν0_pos
  have hkn : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos kTip_pos _
  set N := Nsplit P.toCutoffParams c with hNdef
  set n0 := P.n0 with hn0def
  have hn02 : 2 ≤ n0 := P.two_le_n0
  set ε := c ^ (-(4 / 3) : ℝ) * Real.log c with hε
  have hε0 : 0 ≤ ε := mul_nonneg (Real.rpow_nonneg hc0.le _) hlog
  have hlam : lam c = kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) := lam_eq hc0
  have hlam0 : 0 ≤ lam c := by rw [hlam]; positivity
  have hNle : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  -- splitting
  have hsplit : ∑ n ∈ Finset.Icc 2 N, g n * pi0 n =
      ∑ n ∈ (Finset.Icc 2 N).filter (· ≤ n0), g n * pi0 n +
        ∑ n ∈ Finset.Ioc n0 N, g n * pi0 n := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) (· ≤ n0)]
    congr 2
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdiff : ∑ n ∈ Finset.Icc 2 N, g n * pi0 n -
      ∑ n ∈ Finset.Ioc n0 N, g n * ((1 / airyAi' (airyZero n) ^ 2) ^ 2 /
        (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * ch1 n) =
      ∑ n ∈ (Finset.Icc 2 N).filter (· ≤ n0), g n * pi0 n +
        ∑ n ∈ Finset.Ioc n0 N, g n * (pi0 n - (1 / airyAi' (airyZero n) ^ 2) ^ 2 /
          (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * ch1 n) := by
    rw [hsplit]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  -- low part
  have hL : |∑ n ∈ (Finset.Icc 2 N).filter (· ≤ n0), g n * pi0 n| ≤ Mw * (C4 * P.Kδ * ε) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ n ∈ (Finset.Icc 2 N).filter (· ≤ n0), |g n * pi0 n| ≤
        ∑ n ∈ (Finset.Icc 2 N).filter (· ≤ n0), Mw * pi0 n := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_filter] at hn
      have h2 := (Finset.mem_Icc.mp hn.1).1
      rw [abs_mul, abs_of_nonneg (hpos n h2)]
      exact mul_le_mul_of_nonneg_right (hg n hn.1) (hpos n h2)
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hMw
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ =>
      hpos n (Finset.mem_Icc.mp hn).1)) (hlow.trans (le_of_eq ?_))
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]; omega
    · unfold delta
      rw [hε, show c ^ (-(4 / 3) : ℝ) = c ^ (-(1 / 3) : ℝ) * c ^ (-1 : ℝ) by
        rw [← Real.rpow_add hc0]; norm_num]
      ring
  -- high part
  have hpt : ∀ n ∈ Finset.Ioc n0 N, |g n * (pi0 n - (1 / airyAi' (airyZero n) ^ 2) ^ 2 /
      (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * ch1 n)| ≤
      Mw * (C5 * Cp * ε * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
          lam c * (2 * (n : ℝ) ^ (-(1 / 3) : ℝ) + if n < 2 * n0 then (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ) else 0)) +
        (C5 + C5') * Cp * (c⁻¹ * Real.log c * (c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)))) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨hA, hB⟩ := hmod n hn1 hn2
    have hce := hcell n hn1 hn2
    set p := (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
      ch1 n with hp
    have hdn : (0 : ℝ) < (n : ℝ) - n0 := by
      have : (n0 : ℝ) + 1 ≤ n := by exact_mod_cast hn1
      linarith
    have hsp := pw_split hn1
    have hq0 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.mpr hc0.le) hlog
    have hn20 : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg hn0.le _
    have hn30 : 0 ≤ (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hn0.le _
    have hden : 0 < |(n : ℝ) - N| + 1 := by positivity
    have hE1 : 0 ≤ C5 * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
        lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - n0)) := by positivity
    have hE1T : C5 * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
        lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - n0)) ≤
        C5 * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
          lam c * (2 * (n : ℝ) ^ (-(1 / 3) : ℝ) + if n < 2 * n0 then (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ) else 0)) := by
      refine mul_le_mul_of_nonneg_left ?_ hC5
      have h1 : lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - n0) ≤
          lam c * (2 * (n : ℝ) ^ (-(1 / 3) : ℝ) + if n < 2 * n0 then (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ) else 0) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hsp hlam0
      linarith
    have hE1p := (mul_le_mul_of_nonneg_left hA hE1).trans
      (mul_le_mul_of_nonneg_right hE1T (mul_nonneg hCp hε0))
    have hB0 : 0 ≤ Cp * (c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by positivity
    have hE2 : 0 ≤ C5 * (c⁻¹ * Real.log c) + C5' * (c⁻¹ * Real.log c / (|(n : ℝ) - N| + 1)) := by positivity
    have hE2T : C5 * (c⁻¹ * Real.log c) + C5' * (c⁻¹ * Real.log c / (|(n : ℝ) - N| + 1)) ≤
        (C5 + C5') * (c⁻¹ * Real.log c) := by
      have : c⁻¹ * Real.log c / (|(n : ℝ) - N| + 1) ≤ c⁻¹ * Real.log c :=
        div_le_self hq0 (by linarith [abs_nonneg ((n : ℝ) - N)])
      nlinarith only [this, hC5']
    have hE2p := (mul_le_mul_of_nonneg_left hB hE2).trans
      (mul_le_mul_of_nonneg_right hE2T hB0)
    rw [abs_mul]
    have habs : |pi0 n - p| ≤ C5 * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
          lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - n0)) * p +
        (C5 * (c⁻¹ * Real.log c) + C5' * (c⁻¹ * Real.log c / (|(n : ℝ) - N| + 1))) * p := by
      refine hce.trans (le_of_eq ?_)
      ring
    have hgn := hg n (Finset.mem_Icc.mpr ⟨by omega, hn2⟩)
    refine (mul_le_mul hgn (habs.trans (add_le_add hE1p hE2p)) (abs_nonneg _) hMw).trans (le_of_eq ?_)
    ring
  have hH := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
  have hlamΛ : lam c ≤ kTip ^ (-(2 / 3) : ℝ) := by
    rw [hlam]
    exact mul_le_of_le_one_right hkn.le (Real.rpow_le_one_of_one_le_of_nonpos hc (by norm_num))
  have hNp : (N : ℝ) ^ (2 / 3 : ℝ) ≤ P.ν0 ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) := by
    rw [← Real.mul_rpow hν.le hc0.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hNle (by norm_num)
  have hNp1 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ P.ν0 ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := by
    rw [← Real.mul_rpow hν.le hc0.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hNle (by norm_num)
  have hlamN : lam c * (N : ℝ) ^ (2 / 3 : ℝ) ≤ kTip ^ (-(2 / 3) : ℝ) * P.ν0 ^ (2 / 3 : ℝ) := by
    calc lam c * (N : ℝ) ^ (2 / 3 : ℝ) ≤ (kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ)) *
          (P.ν0 ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ)) := by
          rw [hlam]
          exact mul_le_mul_of_nonneg_left hNp (by positivity)
      _ = kTip ^ (-(2 / 3) : ℝ) * P.ν0 ^ (2 / 3 : ℝ) := by
          have : c ^ (-(2 / 3) : ℝ) * c ^ (2 / 3 : ℝ) = 1 := by
            rw [← Real.rpow_add hc0]; norm_num
          calc _ = kTip ^ (-(2 / 3) : ℝ) * P.ν0 ^ (2 / 3 : ℝ) * (c ^ (-(2 / 3) : ℝ) * c ^ (2 / 3 : ℝ)) := by ring
            _ = _ := by rw [this, mul_one]
  have hT : ∑ n ∈ Finset.Ioc n0 N, ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
      lam c * (2 * (n : ℝ) ^ (-(1 / 3) : ℝ) + if n < 2 * n0 then (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ) else 0)) ≤
      2 + 9 / 2 * kTip ^ (-(2 / 3) : ℝ) * P.ν0 ^ (2 / 3 : ℝ) +
        kTip ^ (-(2 / 3) : ℝ) * n0 * (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := sum_inv_sq_le n0 N
    have h2 := mul_le_mul_of_nonneg_left (sum_third_le n0 N) hlam0
    have h3 := mul_le_mul_of_nonneg_left (sum_pw_split n0 N) hlam0
    have hK : 0 ≤ (n0 : ℝ) * (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ) := by positivity
    have h4 : lam c * (n0 * (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ)) ≤
        kTip ^ (-(2 / 3) : ℝ) * (n0 * (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right hlamΛ hK
    have e2 : lam c * (3 / 2 * (N : ℝ) ^ (2 / 3 : ℝ)) = 3 / 2 * (lam c * (N : ℝ) ^ (2 / 3 : ℝ)) := by ring
    have e3 : lam c * (3 * (N : ℝ) ^ (2 / 3 : ℝ) + n0 * (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ)) =
        3 * (lam c * (N : ℝ) ^ (2 / 3 : ℝ)) + lam c * (n0 * (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ)) := by ring
    rw [e2] at h2
    rw [e3] at h3
    nlinarith only [h1, h2, h3, h4, hlamN]
  have hS : ∑ n ∈ Finset.Ioc n0 N, (C5 * Cp * ε * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
          lam c * (2 * (n : ℝ) ^ (-(1 / 3) : ℝ) + if n < 2 * n0 then (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ) else 0)) +
        (C5 + C5') * Cp * (c⁻¹ * Real.log c * (c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)))) ≤
      C5 * Cp * ε * (2 + 9 / 2 * kTip ^ (-(2 / 3) : ℝ) * P.ν0 ^ (2 / 3 : ℝ) +
        kTip ^ (-(2 / 3) : ℝ) * n0 * (2 * (n0 : ℝ)) ^ (2 / 3 : ℝ)) +
      3 * (C5 + C5') * Cp * P.ν0 ^ (1 / 3 : ℝ) * ε := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left hT (by positivity)) ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 := (sum_two_thirds_le n0 N).trans (mul_le_mul_of_nonneg_left hNp1 (by norm_num : (0 : ℝ) ≤ 3))
    have hq0 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.mpr hc0.le) hlog
    have e : c⁻¹ * Real.log c * c ^ (-(2 / 3) : ℝ) * (3 * (P.ν0 ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ))) =
        3 * P.ν0 ^ (1 / 3 : ℝ) * ε := by
      have : c⁻¹ * c ^ (-(2 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = c ^ (-(4 / 3) : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
      rw [hε]; calc _ = 3 * P.ν0 ^ (1 / 3 : ℝ) * (c⁻¹ * c ^ (-(2 / 3) : ℝ) * c ^ (1 / 3 : ℝ)) * Real.log c := by ring
        _ = _ := by rw [this]; ring
    have h6 : c⁻¹ * Real.log c * (c ^ (-(2 / 3) : ℝ) * ∑ n ∈ Finset.Ioc n0 N, (n : ℝ) ^ (-(2 / 3) : ℝ)) ≤
        3 * P.ν0 ^ (1 / 3 : ℝ) * ε := by
      rw [← e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
    have h7 : (C5 + C5') * Cp * (c⁻¹ * Real.log c * (c ^ (-(2 / 3) : ℝ) * ∑ n ∈ Finset.Ioc n0 N, (n : ℝ) ^ (-(2 / 3) : ℝ))) ≤
        (C5 + C5') * Cp * (3 * P.ν0 ^ (1 / 3 : ℝ) * ε) := mul_le_mul_of_nonneg_left h6 (by positivity)
    refine h7.trans (le_of_eq ?_)
    ring
  have hfin := (abs_add_le _ _).trans (add_le_add hL ((hH.trans (le_of_eq (by rw [← Finset.mul_sum]))).trans
    (mul_le_mul_of_nonneg_left hS hMw)))
  refine hfin.trans (le_of_eq ?_)
  unfold siteB
  ring

/-- **General-weight site error, pointwise core** over `D : UpperDatum` (`cts:upper-vac`,
`ctu:upper-transfer`). -/
theorem site_error_coreOf (D : UpperDatum) (P : UpperParams) {c d rs Mw C5 C5' C4 Cp : ℝ} (hc : 1 ≤ c)
    (hMw : 0 ≤ Mw) (hC5 : 0 ≤ C5) (hC5' : 0 ≤ C5') (hCp : 0 ≤ Cp) (g : ℕ → ℝ)
    (hg : ∀ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), |g n| ≤ Mw)
    (hpos : ∀ n : ℕ, 2 ≤ n → 0 ≤ Pi0Of D P c n)
    (hlow : ∑ n ∈ Finset.Icc 2 P.n0, Pi0Of D P c n ≤ C4 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c)
    (hcell : E8Cl5Of D rs C5 C5' P c d)
    (hmod : ∀ n : ℕ, P.n0 < n → n ≤ Nsplit P.toCutoffParams c →
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1Of D P c n ≤
        Cp * (c ^ (-(4 / 3) : ℝ) * Real.log c) ∧
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1Of D P c n ≤
        Cp * (c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ))) :
    |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), g n * Pi0Of D P c n -
      ∑ n ∈ Finset.Ioc P.n0 (Nsplit P.toCutoffParams c), g n *
        ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
          coshm1Of D P c n)| ≤ siteB P Mw C5 C5' C4 Cp * (c ^ (-(4 / 3) : ℝ) * Real.log c) :=
  site_error_core_gen P hc hMw hC5 hC5' hCp g (Pi0Of D P c) (coshm1Of D P c) hg hpos hlow
    (fun n hn1 hn2 => by
      have hce := hcell n hn1 (by omega)
      simpa only [not_lt.mpr hn2, ite_false, add_zero] using hce)
    hmod

/-- **The site error, pointwise core** (Virasoro specialization). -/
theorem site_error_core (P : UpperParams) {c d rs Mw C5 C5' C4 Cp : ℝ} (hc : 1 ≤ c)
    (hMw : 0 ≤ Mw) (hC5 : 0 ≤ C5) (hC5' : 0 ≤ C5') (hCp : 0 ≤ Cp) (g : ℕ → ℝ)
    (hg : ∀ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), |g n| ≤ Mw)
    (hpos : ∀ n : ℕ, 2 ≤ n → 0 ≤ Pi0 P c n)
    (hlow : ∑ n ∈ Finset.Icc 2 P.n0, Pi0 P c n ≤ C4 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c)
    (hcell : E8Cl5 rs C5 C5' P c d)
    (hmod : ∀ n : ℕ, P.n0 < n → n ≤ Nsplit P.toCutoffParams c →
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1 P c n ≤
        Cp * (c ^ (-(4 / 3) : ℝ) * Real.log c) ∧
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1 P c n ≤
        Cp * (c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ))) :
    |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), g n * Pi0 P c n -
      ∑ n ∈ Finset.Ioc P.n0 (Nsplit P.toCutoffParams c), g n *
        ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
          coshm1 P c n)| ≤ siteB P Mw C5 C5' C4 Cp * (c ^ (-(4 / 3) : ℝ) * Real.log c) :=
  site_error_core_gen P hc hMw hC5 hC5' hCp g (Pi0 P c) (coshm1 P c) hg hpos hlow
    (fun n hn1 hn2 => by
      have hce := hcell n hn1 (by omega)
      simpa only [not_lt.mpr hn2, ite_false, add_zero] using hce)
    hmod

theorem siteB_mono (P : UpperParams) {Mw C5 C5' C4 Cp Mw' D5 D5' D4 Dp : ℝ} (h1 : 0 ≤ Mw) (h2 : 0 ≤ C5)
    (h3 : 0 ≤ C5') (h4 : 0 ≤ C4) (h5 : 0 ≤ Cp) (hM : Mw ≤ Mw') (h6 : C5 ≤ D5) (h7 : C5' ≤ D5')
    (h8 : C4 ≤ D4) (h9 : Cp ≤ Dp) : siteB P Mw C5 C5' C4 Cp ≤ siteB P Mw' D5 D5' D4 Dp := by
  have hk := Real.rpow_nonneg kTip_pos.le (-(2 / 3) : ℝ)
  have hν := Real.rpow_nonneg P.ν0_pos.le (2 / 3 : ℝ)
  have hν' := Real.rpow_nonneg P.ν0_pos.le (1 / 3 : ℝ)
  have hK := P.Kδ_pos.le
  have hq : 0 ≤ (2 * (P.n0 : ℝ)) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
  unfold siteB
  have hD4 := h4.trans h8
  have hD5 := h2.trans h6
  have hD5' := h3.trans h7
  have hDp := h5.trans h9
  have hT : 0 ≤ 2 + 9 / 2 * kTip ^ (-(2 / 3) : ℝ) * P.ν0 ^ (2 / 3 : ℝ) +
      kTip ^ (-(2 / 3) : ℝ) * P.n0 * (2 * (P.n0 : ℝ)) ^ (2 / 3 : ℝ) := by positivity
  have hinner : C4 * P.Kδ + C5 * Cp * (2 + 9 / 2 * kTip ^ (-(2 / 3) : ℝ) * P.ν0 ^ (2 / 3 : ℝ) +
      kTip ^ (-(2 / 3) : ℝ) * P.n0 * (2 * (P.n0 : ℝ)) ^ (2 / 3 : ℝ)) + 3 * (C5 + C5') * Cp * P.ν0 ^ (1 / 3 : ℝ) ≤
      D4 * P.Kδ + D5 * Dp * (2 + 9 / 2 * kTip ^ (-(2 / 3) : ℝ) * P.ν0 ^ (2 / 3 : ℝ) +
      kTip ^ (-(2 / 3) : ℝ) * P.n0 * (2 * (P.n0 : ℝ)) ^ (2 / 3 : ℝ)) + 3 * (D5 + D5') * Dp * P.ν0 ^ (1 / 3 : ℝ) := by
    gcongr
  have hin0 : 0 ≤ D4 * P.Kδ + D5 * Dp * (2 + 9 / 2 * kTip ^ (-(2 / 3) : ℝ) * P.ν0 ^ (2 / 3 : ℝ) +
      kTip ^ (-(2 / 3) : ℝ) * P.n0 * (2 * (P.n0 : ℝ)) ^ (2 / 3 : ℝ)) + 3 * (D5 + D5') * Dp * P.ν0 ^ (1 / 3 : ℝ) := by
    have := h4.trans h8; have := h2.trans h6; have := h3.trans h7; have := h5.trans h9; positivity
  exact mul_le_mul hM hinner (by
    have := h2.trans h6; have := h3.trans h7; have := h5.trans h9; positivity) (h1.trans hM)

/-- Bridge from Virasoro `E10` to `E10Of virasoroOuterTipDatum virasoroTipThermalDatum` via
`virasoro_tip_window_eq` and `xsplitOf_virasoro_pos`. -/
theorem e10Of_of_virasoro (h10 : E10) :
    E10Of virasoroOuterTipDatum virasoroTipThermalDatum := by
  obtain ⟨τ0, hτ0, r0, hr0, hE⟩ := h10
  obtain ⟨ρ, hρ, hwin⟩ := UpperE7.virasoro_tip_window_eq
  refine ⟨τ0, hτ0, min r0 (ρ / 2), lt_min hr0 (half_pos hρ), fun rs hrs hrsr => ?_⟩
  have hrsρ : rs ≤ ρ / 2 := hrsr.trans (min_le_right _ _)
  obtain ⟨R, hR, hP0⟩ := hE rs hrs (hrsr.trans (min_le_left _ _))
  refine ⟨R, hR, fun P₀ hP₀ => ?_⟩
  obtain ⟨C, hC, hP⟩ := hP0 P₀ hP₀
  refine ⟨C, hC, fun P hPe hPR D_ hD_ => ?_⟩
  obtain ⟨c0, hc0⟩ := hP P hPe hPR D_ hD_
  refine ⟨max c0 1, fun c hc d hd => ?_⟩
  have hcpos : 0 < c := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hc)
  have hxsp : xsplitOf virasoroOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c :=
    UpperE6.xsplitOf_virasoro_pos P.toCutoffParams hcpos
  have hxeq : ∀ x : ℝ, xiStar - rs ≤ x →
      sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x = sigmaHat P.toCutoffParams c x ∧
      GgeoOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c x = Ggeo P.toCutoffParams c x := by
    intro x hx
    have hxρ : xiStar - ρ < x := by linarith only [hx, hrsρ, hρ]
    obtain ⟨hτ, hF⟩ := hwin P.toCutoffParams c x hxρ
    refine ⟨?_, ?_⟩
    · unfold sigmaHatOf sigmaHat; rw [hτ]
    · unfold GgeoOf Ggeo; rw [hF]; rfl
  obtain ⟨hRad, hchart, A, g1, hA, hAb, hident, hg, hjet⟩ := hc0 c ((le_max_left _ _).trans hc) d hd
  refine ⟨hRad, fun x hx1 hx2 => ?_, A, g1, hA, hAb, fun x hx1 hx2 => ?_, hg, hjet⟩
  · rw [(hxeq x hx1).1]
    exact hchart x hx1 (hxsp ▸ hx2)
  · rw [(hxeq x hx1).1, (hxeq x hx1).2]
    exact hident x hx1 (hxsp ▸ hx2)

/-- **General-weight site-sum error** over `D : UpperDatum` and `T : TipThermalDatum D.toOuterTipDatum`
(`cts:upper-vac`, `ctu:upper-transfer`): the actual weighted site sum equals the model sum over
`n_0 < n ≤ N` up to `O(c^{-4/3} log c)`. -/
theorem window_site_error_ofOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (h10 : E10Of D.toOuterTipDatum T) :
    UniformEstBuf fun _rs _ C P c _d =>
      |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
          windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
            (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) * Pi0Of D P c n -
        ∑ n ∈ Finset.Ioc P.n0 (Nsplit P.toCutoffParams c),
          windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
            (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) *
            ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
              coshm1Of D P c n)| ≤ C * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  obtain ⟨τ0, hτ0, h10u⟩ := h10
  have A1 := UniformEstBuf.plus (e8cl3Of D)
  have A2 := UniformEstBuf.plus (e8cl4Of D)
  have A3 := UniformEstBuf.plus (e8cl5Of D)
  have A4 := UniformEstBuf.plus (pi_model_size_bufOf D)
  have A5 := UniformEstBuf.plus (UniformEst.toBuf h10u)
  have A45 := UniformEstBuf.and A4 A5 MonoSt.plus MonoSt.plus
  have A345 := UniformEstBuf.and A3 A45 MonoSt.plus (MonoSt.and MonoSt.plus MonoSt.plus)
  have A2345 := UniformEstBuf.and A2 A345 MonoSt.plus
    (MonoSt.and MonoSt.plus (MonoSt.and MonoSt.plus MonoSt.plus))
  have hall := UniformEstBuf.and A1 A2345 MonoSt.plus
    (MonoSt.and MonoSt.plus (MonoSt.and MonoSt.plus (MonoSt.and MonoSt.plus MonoSt.plus)))
  refine UniformEstBuf.bind' hall ?_
  obtain ⟨rg, hrg, hrgξ, hgeo⟩ := window_chart_boundsOf D.toOuterTipDatum
  refine ⟨rg, hrg, fun rs hrs hrsr => ⟨⟨kTip / 10, fun _ => 0, 0, 0⟩,
    by have := kTip_pos; positivity, fun P₀ hP₀ C₁ hC₁ => ⟨1, le_rfl, fun P hP hPR C₁' hC₁' => ?_⟩⟩⟩
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hν : P.toCutoffParams.ν0 ≤ kTip / 10 := hP ▸ hP₀.1
  refine ⟨siteB P C₁ C₁ C₁' C₁' C₁', ?_, fun D_ hD => ?_⟩
  · have := siteB_mono P (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0) hC₁0 hC₁0 hC₁' hC₁' hC₁'
    refine le_trans ?_ this
    unfold siteB; simp
  have hev := hgeo rs hrs hrsr P.toCutoffParams hν
  obtain ⟨c₀, hc₀⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨c₀, fun c hc d hd hS => ?_⟩
  obtain ⟨hG, hc1⟩ := hc₀ c hc
  obtain ⟨⟨_, _, _, _, _, _, hpos⟩, ⟨_, C4, -, -, hC4, hC4le, hlow⟩, ⟨C5, C5', hC5, hC5le, hC5', hC5'le, hcell⟩,
    ⟨_, Cp, -, -, hCp, hCple, hmod⟩, ⟨Mw, _, hMw, hMwle, -, -, h10c⟩⟩ := hS
  obtain ⟨hlo, hhi, hN, ⟨hNlo, hNhi⟩, hS', hL, hLlo, huhi, hderiv, hcont, hχ⟩ := hG
  obtain ⟨hRad, hchart, A, g1, hA, hAb, hident, hg, hjet⟩ := h10c
  have hc0 : 0 < c := by linarith
  have hwb : ∀ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
      |windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
        (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n)| ≤ Mw := fun n hn => by
    obtain ⟨hx, -⟩ := hχ n hn
    have hch : |-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c
        (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n))| < kappaComb * τ0 / (2 * lam c) := by
      rw [abs_neg]; exact hchart _ hx.1 hx.2
    have h1 := hAb (((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c
        (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n))) : ℝ) : ℂ) (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hch)
    rw [hident _ hx.1 hx.2] at h1
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  have hcore := site_error_coreOf D P (c := c) (d := d) (rs := rs) hc1 hMw hC5 hC5' hCp
    (fun n => windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n)) hwb hpos hlow hcell hmod
  refine hcore.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.rpow_nonneg hc0.le _)
    (Real.log_nonneg hc1)))
  exact siteB_mono P hMw hC5 hC5' hC4 hCp hMwle hC5le hC5'le hC4le hCple

/-- **The site-sum error** (Virasoro specialization, re-derived from `window_site_error_ofOf`). -/
theorem window_site_error_of (h10 : E10) :
    UniformEstBuf fun _rs _ C P c _d =>
      |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
          windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c n) * Pi0 P c n -
        ∑ n ∈ Finset.Ioc P.n0 (Nsplit P.toCutoffParams c),
          windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c n) *
            ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
              coshm1 P c n)| ≤ C * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  obtain ⟨r0, hr0, hOf⟩ := window_site_error_ofOf virasoroUpperDatum virasoroTipThermalDatum
    (e10Of_of_virasoro h10)
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrsr => ?_⟩
  obtain ⟨R, hR, hP0⟩ := hOf rs hrs hrsr
  refine ⟨⟨min R.ν0max (kTip / 10), R.Kmin, R.CIlin, R.n0min⟩, lt_min hR (by positivity), fun P₀ hP₀ => ?_⟩
  have hP₀R : R.ok0 P₀ := ⟨hP₀.1.trans (min_le_left _ _), hP₀.2⟩
  have hν10 : P₀.ν0 ≤ kTip / 10 := hP₀.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hP0 P₀ hP₀R
  obtain ⟨c1v, hc1v, hvir⟩ := wtipOf_virasoro_eventually P₀ hν10
  obtain ⟨c1m, hc1m, hm⟩ := chiTildeOf_mono virasoroOuterTipDatum P₀ hν10
  refine ⟨C, hC, fun P hPe hPR => ?_⟩
  have hPR' : R.ok P := ⟨hPe ▸ hP₀R, hPR.2.1, hPR.2.2⟩
  obtain ⟨C', hC', hD⟩ := hP P hPe hPR'
  refine ⟨C', hC', fun D_ hD_ => ?_⟩
  obtain ⟨c0, hc0⟩ := hD D_ hD_
  refine ⟨max c0 (max c1v (max c1m 1)), fun c hc d hd => ?_⟩
  have hcv : c1v ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcm : c1m ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc
  have hcpos : 0 < c := by
    have := ((le_max_right c1m 1).trans ((le_max_right c1v _).trans (le_max_right c0 _))).trans hc
    linarith
  obtain ⟨-, -, -, hPi0, hcosh, -⟩ := hvir c hcv
  have hfun : chiTildeOf virasoroOuterTipDatum P.toCutoffParams c = chiTilde P.toCutoffParams c :=
    UpperE6.chiTildeOf_virasoro_fun P.toCutoffParams hcpos
  have hw_eq : ∀ n : ℕ, 1 ≤ n →
      windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c
        (chiTildeOf virasoroOuterTipDatum P.toCutoffParams c (n : ℝ)) =
      windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c (n : ℝ)) := fun n hn => by
    have hxi : xiStar < chiTilde P.toCutoffParams c (n : ℝ) := by
      have h1 := (hm c hcm).2 (n : ℝ) (by exact_mod_cast hn)
      rw [← hPe] at h1
      simpa only [hfun] using h1
    rw [hfun]
    unfold windowCombWeightOf windowCombWeight
    rw [GgeoOf_virasoro_ge P.toCutoffParams c hxi.le]
  have hres := hc0 c ((le_max_left _ _).trans hc) d hd
  have hS1 : ∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c
          (chiTildeOf virasoroOuterTipDatum P.toCutoffParams c (n : ℝ)) * Pi0Of virasoroUpperDatum P c n =
      ∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c (n : ℝ)) * Pi0 P c n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    rw [hw_eq n (by omega), hPi0 P hPe n]
  have hS2 : ∑ n ∈ Finset.Ioc P.n0 (Nsplit P.toCutoffParams c),
        windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c
          (chiTildeOf virasoroOuterTipDatum P.toCutoffParams c (n : ℝ)) *
          ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
            coshm1Of virasoroUpperDatum P c n) =
      ∑ n ∈ Finset.Ioc P.n0 (Nsplit P.toCutoffParams c),
        windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c (n : ℝ)) *
          ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
            coshm1 P c n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    have hn1 : 1 ≤ n := by have := P.two_le_n0; omega
    have hn2N : n ≤ 2 * Nsplit P₀ c := by rw [← hPe]; omega
    rw [hw_eq n hn1, (hcosh P hPe n hn1 hn2N).1]
  simpa only [virasoroUpperDatum_toOuterTipDatum, hS1, hS2] using hres

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5SiteError.site_error_coreOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_error_coreOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5SiteError.window_site_error_ofOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_site_error_ofOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5SiteError.window_site_error_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_site_error_of

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5SiteError
