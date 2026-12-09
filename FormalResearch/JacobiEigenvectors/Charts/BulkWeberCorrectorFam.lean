module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrectorData

/-!
# Paper J, Phase III P4: uniform `O(h²)` of the model defect from a uniform expansion plus a pointwise bound

`uniform_of_paf_pointwise` is the uniformisation step that replaces the compactness-in-`h` argument of
`localized_eng_corr_uniform` (which would need `C^{m+1}` dependence of the Weber flow on `h` with jointly continuous
derivatives): a family with a *uniform* polynomial expansion of order `3` (`PAF`, P3) and a *pointwise* bound `O(h²)`
(`thm:eng-corr` at each parameter) has a uniform bound `O(h²)`, because a polynomial that is `O(h²)` has vanishing
coefficients of `h⁰` and `h¹`.

`model_defect_uniform`, `model_cas_uniform` apply it to the two rows of the defect and to the Casoratian of the model
chain at `K = 0`, `m = 1` (row `(g₀, 0)`), with the expansions of `weber_symbolExp_family` and `PAF.shift`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Finset Polynomial Filter Topology
open FormalResearch.JacobiEigenvectors.Engine

/-- A polynomial that is `O(h²)` near `0` has vanishing constant and linear coefficients. -/
lemma poly_coeff_of_sq_bound {p : ℝ[X]} {A δ : ℝ} (hδ : 0 < δ)
    (H : ∀ h : ℝ, |h| < δ → |p.eval h| ≤ A * |h| ^ 2) : p.coeff 0 = 0 ∧ p.coeff 1 = 0 := by
  have h0 : p.eval 0 = 0 := by
    have := H 0 (by simpa using hδ)
    simpa using this
  have hc0 : p.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  refine ⟨hc0, ?_⟩
  set q := p.divX with hq
  have hqX : q * X = p := by
    have := Polynomial.divX_mul_X_add p
    rw [hc0] at this
    simpa using this
  have hpq : ∀ h : ℝ, p.eval h = q.eval h * h := by
    intro h
    calc p.eval h = (q * X).eval h := by rw [hqX]
      _ = q.eval h * h := by simp [eval_mul]
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |q.eval h| ≤ A * |h| := by
    have h1 : {h : ℝ | |h| < δ} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hδ)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1, self_mem_nhdsWithin] with h hh hne
    have hpos : 0 < |h| := abs_pos.mpr hne
    have := H h hh
    rw [hpq, abs_mul] at this
    nlinarith [this]
  have hlim : Tendsto (fun h => q.eval h) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun h => A * |h|) ?_ ?_
    · filter_upwards [hev] with h hh using by simpa using hh
    · have hc : Continuous (fun h : ℝ => A * |h|) := by fun_prop
      have : Tendsto (fun h : ℝ => A * |h|) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto (0 : ℝ)
      exact this.mono_left nhdsWithin_le_nhds
  have hlim' : Tendsto (fun h => q.eval h) (𝓝[≠] 0) (𝓝 (q.eval 0)) :=
    (q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have hq0 : q.eval 0 = 0 := tendsto_nhds_unique hlim' hlim
  have := hq0
  rw [← Polynomial.coeff_zero_eq_eval_zero, hq, Polynomial.coeff_divX] at this
  simpa using this

/-- **Uniform `O(h²)` from a uniform order-`3` expansion and a pointwise `O(h²)` bound.** -/
theorem uniform_of_paf_pointwise {α : Type*} {S : Set α} {f : α → ℝ → ℝ} (hf : PAF S 3 f)
    (hpt : ∀ a ∈ S, ∃ C δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ → |f a h| ≤ C * |h| ^ 2) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ h : ℝ, |h| < δ → |f a h| ≤ C * |h| ^ 2 := by
  obtain ⟨D, C, K, δ, hC, hK, hδ, hδ1, H⟩ := hf.norm
  refine ⟨(D + 1) * C + K, δ, hδ, fun a ha h hh => ?_⟩
  obtain ⟨p, hp, hc, hr⟩ := H a ha
  obtain ⟨Ca, δa, hδa, hCa⟩ := hpt a ha
  have h1 : |h| ≤ 1 := (hh.trans_le hδ1).le
  -- `p = O(h²)` near `0`
  have hsmall : ∀ t : ℝ, |t| < min δ δa → |p.eval t| ≤ (Ca + K) * |t| ^ 2 := by
    intro t ht
    have ht1 : |t| < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : |t| < δa := lt_of_lt_of_le ht (min_le_right _ _)
    have e1 := hr t ht1
    have e2 := hCa t ht2
    have ht3 : |t| ^ 3 ≤ |t| ^ 2 := pow_le_pow_of_le_one (abs_nonneg t) ((ht1.trans_le hδ1).le) (by norm_num)
    have : |p.eval t| ≤ |f a t| + |f a t - p.eval t| := by
      have := abs_sub (f a t) (f a t - p.eval t)
      rw [sub_sub_cancel] at this
      exact this
    nlinarith [mul_le_mul_of_nonneg_left ht3 hK]
  obtain ⟨hc0, hc1⟩ := poly_coeff_of_sq_bound (lt_min hδ hδa) hsmall
  -- `p = X² r` with `r = divX (divX p)`
  set r := (p.divX).divX with hrdef
  have hpr : ∀ t : ℝ, p.eval t = r.eval t * t ^ 2 := by
    intro t
    have e1 := Polynomial.divX_mul_X_add p
    have e2 := Polynomial.divX_mul_X_add p.divX
    rw [hc0] at e1
    rw [Polynomial.coeff_divX, zero_add, hc1] at e2
    simp only [map_zero, add_zero] at e1 e2
    conv_lhs => rw [← e1, ← e2]
    simp [eval_mul]; ring
  have hrdeg : r.natDegree ≤ D :=
    (Polynomial.natDegree_divX_le.trans Polynomial.natDegree_divX_le).trans hp
  have hrc : ∀ n, |r.coeff n| ≤ C := fun n => by
    rw [hrdef, Polynomial.coeff_divX, Polynomial.coeff_divX]; exact hc _
  have hR := eval_abs_le hrdeg hrc h1
  have e1 := hr h hh
  have h3 : |h| ^ 3 ≤ |h| ^ 2 := pow_le_pow_of_le_one (abs_nonneg h) h1 (by norm_num)
  have hsq : |h| ^ 2 = h ^ 2 := sq_abs h
  have hpe : |p.eval h| ≤ (D + 1) * C * |h| ^ 2 := by
    rw [hpr, abs_mul, abs_pow, hsq]
    exact mul_le_mul_of_nonneg_right hR (sq_nonneg h)
  have : |f a h| ≤ |f a h - p.eval h| + |p.eval h| := by
    have := abs_sub (f a h) (p.eval h)
    have h2 := abs_add_le (f a h - p.eval h) (p.eval h)
    rw [sub_add_cancel] at h2
    exact h2
  nlinarith [mul_le_mul_of_nonneg_left h3 hK]

section Family

variable {α : Type*} {S : Set α}

/-- **Uniform expansions of the model rows** (`K = 0`, `m = 1`, row `(g₀, 0)`): for a family of data with common `BSB`
bounds, the two components of the defect row, the Casoratian `F_cas` of the model chain `(pp₀, qq₀, g₀, 0)` with the Weber
propagators, and the entries of `Π_±` have uniform expansions (`weber_symbolExp_family`, `PAF.shift`). -/
theorem model_family_facts {L R a' b' B : ℝ} (hL : L < a') (hR : b' < R) (hB : 0 ≤ B)
    (Y pp0 qq0 g0 : α → ℝ → ℝ) (U : α → ℝ)
    (hY : ∀ a ∈ S, BSB (Icc L R) 4 B (Y a)) (hpp : ∀ a ∈ S, BSB (Icc L R) 3 B (pp0 a))
    (hqq : ∀ a ∈ S, |qq0 a (U a)| ≤ B) (hg : ∀ a ∈ S, BSB (Icc L R) 3 B (g0 a))
    (hU : ∀ a ∈ S, U a ∈ Icc a' b') :
    (∀ k : Fin 2, PAF S 3 (fun a h => defectRow (fun s _ => pp0 a s) (fun u _ => qq0 a u)
      (fun u _ => g0 a u) (fun _ _ => 0) (weberPiP (Y a)) (weberPiM (Y a)) (U a) h k)) ∧
    PAF S 3 (fun a h => Fcas (fun s _ => pp0 a s) (fun u _ => g0 a u) (fun _ _ => 0) (weberPiM (Y a)) (U a) h) ∧
    (∃ B' δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ h : ℝ, |h| < δ → ∀ i j,
      |weberPiP (Y a) (U a) h i j| ≤ B' ∧ |weberPiM (Y a) (U a) h i j| ≤ B') := by
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := weber_symbolExp_family (S := S) hL hR hB Y pp0 qq0 U hY hpp hqq hU
  have sh : ∀ c : ℝ, PAF S 3 (fun a h => g0 a (U a + c * h)) := fun c =>
    PAF.shift hL hR hB g0 U hg hU c
  have gp : PAF S 3 (fun a h => g0 a (U a + h)) := (sh 1).congr fun a _ h => by ring_nf
  have gm : PAF S 3 (fun a h => g0 a (U a - h)) := (sh (-1)).congr fun a _ h => by ring_nf
  have g0' : PAF S 3 (fun a h => g0 a (U a)) := (sh 0).congr fun a _ h => by simp
  have gph : PAF S 3 (fun a h => g0 a (U a + h / 2)) := (sh (1 / 2)).congr fun a _ h => by ring_nf
  have gmh : PAF S 3 (fun a h => g0 a (U a - h / 2)) := (sh (-1 / 2)).congr fun a _ h => by ring_nf
  refine ⟨fun k => ?_, ?_, ?_⟩
  · fin_cases k
    · refine ((((F1 0 0).mul gp).add ((F2 0 0).mul gm)).sub (F4.mul g0')).congr fun a _ h => ?_
      simp [defectRow, vrow, rowMul]
      ring
    · refine (((F1 0 1).mul gp).add ((F2 0 1).mul gm)).congr fun a _ h => ?_
      simp [defectRow, vrow, rowMul]
      ring
  · refine (((F3 0 1).mul gph).mul gmh).congr fun a _ h => ?_
    simp [Fcas, rowDet, vrow, rowMul]
    ring
  · have key : ∀ i j : Fin 2, ∃ Bf δf : ℝ, 0 < δf ∧ ∀ a ∈ S, ∀ h : ℝ, |h| < δf →
        |weberPiP (Y a) (U a) h i j| ≤ Bf ∧ |weberPiM (Y a) (U a) h i j| ≤ Bf := by
      intro i j
      obtain ⟨b1, d1, hd1, H1⟩ := (F5 i j).bdd
      obtain ⟨b2, d2, hd2, H2⟩ := (F6 i j).bdd
      refine ⟨max b1 b2, min d1 d2, lt_min hd1 hd2, fun a ha h hh => ⟨?_, ?_⟩⟩
      · exact (H1 a ha h (lt_of_lt_of_le hh (min_le_left _ _))).trans (le_max_left _ _)
      · exact (H2 a ha h (lt_of_lt_of_le hh (min_le_right _ _))).trans (le_max_right _ _)
    choose Bf δf hδf Hf using key
    have hmin : ∀ i j, min (min (δf 0 0) (δf 0 1)) (min (δf 1 0) (δf 1 1)) ≤ δf i j := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [min_le_iff]
    have hmax : ∀ i j, Bf i j ≤ max (max (Bf 0 0) (Bf 0 1)) (max (Bf 1 0) (Bf 1 1)) := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [le_max_iff]
    refine ⟨max (max (Bf 0 0) (Bf 0 1)) (max (Bf 1 0) (Bf 1 1)),
      min (min (δf 0 0) (δf 0 1)) (min (δf 1 0) (δf 1 1)),
      lt_min (lt_min (hδf 0 0) (hδf 0 1)) (lt_min (hδf 1 0) (hδf 1 1)), fun a ha h hh i j => ?_⟩
    obtain ⟨h1, h2⟩ := Hf i j a ha h (lt_of_lt_of_le hh (hmin i j))
    exact ⟨h1.trans (hmax i j), h2.trans (hmax i j)⟩

end Family

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.uniform_of_paf_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_of_paf_pointwise

end FormalResearch.JacobiEigenvectors.Charts
