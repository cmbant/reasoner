module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Jet

/-!
# FIVE-U package E1, jets of `τ` and `τ^p` near the tip (tool for the derivatives of `τ̂`)

* `tau_jet`: `τ = langerTau` has the weight-`1` jet `(τ, τ', τ'', τ''')` (`τ ≤ (1+C_1) r`, derivatives bounded);
* `WJet.rpow_neg`: for `p ≤ 0`, `τ^p` has the weight-`p` jet (`τ ≥ (4/5) r`).
Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

lemma WJet.const_mul {f f1 f2 f3 : ℝ → ℝ} {α B : ℝ} (k : ℝ) (hf : WJet f f1 f2 f3 α B) :
    WJet (fun x => k * f x) (fun x => k * f1 x) (fun x => k * f2 x) (fun x => k * f3 x) α (|k| * B) := by
  refine ⟨fun x hx => ?_, fun x hx hr => ?_⟩
  · obtain ⟨a0, a1, a2⟩ := hf.1 x hx
    exact ⟨a0.const_mul k, a1.const_mul k, a2.const_mul k⟩
  · obtain ⟨a0, a1, a2, a3⟩ := hf.2 x hx hr
    have hk := abs_nonneg k
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_mul] <;> nlinarith only [a0, a1, a2, a3, hk]

/-- The jet of `τ = langerTau` at the tip, weight `1`. -/
lemma tau_jet : ∃ B : ℝ, 0 < B ∧ WJet langerTau (deriv langerTau) (deriv (deriv langerTau))
    (deriv (deriv (deriv langerTau))) 1 B ∧ ∀ x : ℝ, xiStar < x → x - xiStar ≤ 1 →
      |deriv langerTau x| ≤ B ∧ |deriv (deriv langerTau) x| ≤ B ∧ |deriv (deriv (deriv langerTau)) x| ≤ B := by
  have hxi := xiStar_pos
  have hO : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have h4 := contDiffOn_langerTau 4
  have h1 : ContDiffOn ℝ 3 (deriv langerTau) (Ioi 0) := h4.deriv_of_isOpen hO (by norm_num)
  have h2 : ContDiffOn ℝ 2 (deriv (deriv langerTau)) (Ioi 0) := h1.deriv_of_isOpen hO (by norm_num)
  have h3 : ContDiffOn ℝ 1 (deriv (deriv (deriv langerTau))) (Ioi 0) := h2.deriv_of_isOpen hO (by norm_num)
  have hdiff : ∀ {f : ℝ → ℝ} {m : WithTop ℕ∞}, ContDiffOn ℝ m f (Ioi 0) → m ≠ 0 → ∀ x : ℝ, 0 < x →
      DifferentiableAt ℝ f x := by
    intro f m hf hm x hx
    exact (hf.differentiableOn hm).differentiableAt (Ioi_mem_nhds hx)
  have hcomp : IsCompact (Icc xiStar (xiStar + 1)) := isCompact_Icc
  have hsub : Icc xiStar (xiStar + 1) ⊆ Ioi 0 := fun y hy => lt_of_lt_of_le hxi hy.1
  obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn (h1.continuousOn.mono hsub)
  obtain ⟨M2, hM2⟩ := hcomp.exists_bound_of_continuousOn (h2.continuousOn.mono hsub)
  obtain ⟨M3, hM3⟩ := hcomp.exists_bound_of_continuousOn (h3.continuousOn.mono hsub)
  have hC := c1K0_pos
  set B : ℝ := (1 + c1K0) + |M1| + |M2| + |M3| + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B, hB0, ⟨fun x hx => ?_, fun x hx hr => ?_⟩, fun x hx hr => ?_⟩
  · have hx0 : 0 < x := hxi.trans hx
    exact ⟨(hdiff h4 (by norm_num) x hx0).hasDerivAt, (hdiff h1 (by norm_num) x hx0).hasDerivAt,
      (hdiff h2 (by norm_num) x hx0).hasDerivAt⟩
  · have hr0 : 0 < x - xiStar := sub_pos.mpr hx
    have hmem : x ∈ Icc xiStar (xiStar + 1) := ⟨hx.le, by linarith⟩
    have a1 := hM1 x hmem
    have a2 := hM2 x hmem
    have a3 := hM3 x hmem
    rw [Real.norm_eq_abs] at a1 a2 a3
    have hr1 : 1 ≤ (x - xiStar) ^ (-(1 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr (by norm_num)
    have hr2 : 1 ≤ (x - xiStar) ^ (-(2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr (by norm_num)
    have hr0' : (x - xiStar) ^ (1 - 1 : ℝ) = 1 := by norm_num
    have hr1' : (x - xiStar) ^ (1 - 2 : ℝ) = (x - xiStar) ^ (-(1 : ℝ)) := by norm_num
    have hr2' : (x - xiStar) ^ (1 - 3 : ℝ) = (x - xiStar) ^ (-(2 : ℝ)) := by norm_num
    have hr3 : (x - xiStar) ^ (1 : ℝ) = x - xiStar := Real.rpow_one _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hr3, abs_of_pos (langerTau_pos_of_gt hx)]
      have := langerTau_le_lin hx.le hr
      nlinarith only [this, abs_nonneg M1, abs_nonneg M2, abs_nonneg M3, hr0]
    · rw [hr0']
      nlinarith only [a1, le_abs_self M1, abs_nonneg M2, abs_nonneg M3, hC]
    · rw [hr1']
      have := mul_le_mul_of_nonneg_left hr1 hB0.le
      nlinarith only [a2, le_abs_self M2, abs_nonneg M1, abs_nonneg M3, this, hC]
    · rw [hr2']
      have := mul_le_mul_of_nonneg_left hr2 hB0.le
      nlinarith only [a3, le_abs_self M3, abs_nonneg M1, abs_nonneg M2, this, hC]
  · have hmem : x ∈ Icc xiStar (xiStar + 1) := ⟨hx.le, by linarith⟩
    have a1 := hM1 x hmem
    have a2 := hM2 x hmem
    have a3 := hM3 x hmem
    rw [Real.norm_eq_abs] at a1 a2 a3
    refine ⟨?_, ?_, ?_⟩
    · nlinarith only [a1, le_abs_self M1, abs_nonneg M2, abs_nonneg M3, hC]
    · nlinarith only [a2, le_abs_self M2, abs_nonneg M1, abs_nonneg M3, hC]
    · nlinarith only [a3, le_abs_self M3, abs_nonneg M1, abs_nonneg M2, hC]


/-- `|a|·u^q` with `|a| ≤ A r^s`, `u^q ≤ K r^q`. -/
lemma term_bd {r s q A K a uq : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (_hK : 0 ≤ K) (ha : |a| ≤ A * r ^ s)
    (hu : uq ≤ K * r ^ q) (hu0 : 0 ≤ uq) : |a| * uq ≤ A * K * r ^ (s + q) := by
  rw [Real.rpow_add hr]
  have := mul_le_mul ha hu hu0 (by positivity)
  nlinarith only [this]

/-- **The jet of `τ^p`** (`p ≤ 0`) near the tip, weight `p`. -/
lemma WJet.rpow_neg {τ τ1 τ2 τ3 : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hτ : WJet τ τ1 τ2 τ3 1 B)
    (hpos : ∀ x : ℝ, xiStar < x → 0 < τ x)
    (hlow : ∀ x : ℝ, xiStar < x → x - xiStar ≤ 1 → 4 / 5 * (x - xiStar) ≤ τ x) {p : ℝ} (hp : p ≤ 0) :
    ∃ g1 g2 g3 : ℝ → ℝ, ∃ B' : ℝ, 0 ≤ B' ∧ WJet (fun x => τ x ^ p) g1 g2 g3 p B' := by
  set g1 : ℝ → ℝ := fun x => τ1 x * p * τ x ^ (p - 1) with hg1
  set g2 : ℝ → ℝ := fun x => p * (τ2 x * τ x ^ (p - 1) + (p - 1) * (τ1 x ^ 2 * τ x ^ (p - 2))) with hg2
  set g3 : ℝ → ℝ := fun x => p * (τ3 x * τ x ^ (p - 1) + 3 * (p - 1) * (τ1 x * τ2 x) * τ x ^ (p - 2) +
    (p - 1) * (p - 2) * τ1 x ^ 3 * τ x ^ (p - 3)) with hg3
  set m : ℝ := 4 / 5 with hm
  set B' : ℝ := m ^ p + |p| * B * m ^ (p - 1) + |p| * (B * m ^ (p - 1) + |p - 1| * (B * B) * m ^ (p - 2)) +
    |p| * (B * m ^ (p - 1) + 3 * |p - 1| * (B * B) * m ^ (p - 2) + |p - 1| * |p - 2| * (B * B * B) * m ^ (p - 3))
    with hB'
  refine ⟨g1, g2, g3, B', by positivity, fun x hx => ?_, fun x hx hr => ?_⟩
  · obtain ⟨a0, a1, a2⟩ := hτ.1 x hx
    have hne : τ x ≠ 0 := (hpos x hx).ne'
    refine ⟨?_, ?_, ?_⟩
    · exact (a0.rpow_const (Or.inl hne)).congr_deriv rfl
    · have h1 := a1.mul_const p
      have h2 := a0.rpow_const (p := p - 1) (Or.inl hne)
      have h3 := h1.mul h2
      refine h3.congr_deriv ?_
      have : p - 1 - 1 = p - 2 := by ring
      rw [this]; simp only [hg2]; ring
    · have e1 := a2.mul (a0.rpow_const (p := p - 1) (Or.inl hne))
      have hsq : HasDerivAt (fun y => τ1 y ^ 2) (2 * τ1 x * τ2 x) x :=
        ((a1.mul a1).congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp only [Pi.mul_apply]; ring)
      have e2 := (hsq.mul (a0.rpow_const (p := p - 2) (Or.inl hne))).const_mul (p - 1)
      have e3 := (e1.add e2).const_mul p
      refine e3.congr_deriv ?_
      have h1 : p - 1 - 1 = p - 2 := by ring
      have h2 : p - 2 - 1 = p - 3 := by ring
      rw [h1, h2]; simp only [hg3]; ring
  · have hr0 : 0 < x - xiStar := sub_pos.mpr hx
    set r := x - xiStar with hrdef
    obtain ⟨b0, b1, b2, b3⟩ := hτ.2 x hx hr
    have hu0 := hpos x hx
    have hul := hlow x hx hr
    have hmr : 0 < m * r := by positivity
    have hq : ∀ q : ℝ, q ≤ 0 → τ x ^ q ≤ m ^ q * r ^ q := by
      intro q hq
      rw [← Real.mul_rpow (by norm_num) hr0.le]
      exact Real.rpow_le_rpow_of_nonpos hmr hul hq
    have hq0 : ∀ q : ℝ, 0 ≤ τ x ^ q := fun q => (Real.rpow_pos_of_pos hu0 q).le
    have hmq : ∀ q : ℝ, 0 ≤ m ^ q := fun q => Real.rpow_nonneg (by norm_num) q
    have hp1 : p - 1 ≤ 0 := by linarith
    have hp2 : p - 2 ≤ 0 := by linarith
    have hp3 : p - 3 ≤ 0 := by linarith
    have u0 := hq p hp
    have u1 := hq (p - 1) hp1
    have u2 := hq (p - 2) hp2
    have u3 := hq (p - 3) hp3
    have r_nn : ∀ s : ℝ, 0 ≤ r ^ s := fun s => Real.rpow_nonneg hr0.le s
    have c1 : |τ1 x| ≤ B * r ^ (1 - 1 : ℝ) := b1
    have c2 : |τ2 x| ≤ B * r ^ (1 - 2 : ℝ) := b2
    have c3 : |τ3 x| ≤ B * r ^ (1 - 3 : ℝ) := b3
    have one0 : r ^ (1 - 1 : ℝ) = 1 := by norm_num
    have c1' : |τ1 x| ≤ B := by rw [one0] at c1; linarith only [c1]
    have hB0 : (0 : ℝ) ≤ B := hB
    have bB : 0 ≤ B' := by positivity
    -- exponent bookkeeping
    have ex1 : (1 - 1 : ℝ) + (p - 1) = p - 1 := by ring
    have ex2 : (1 - 2 : ℝ) + (p - 1) = p - 2 := by ring
    have ex3 : (0 : ℝ) + (p - 2) = p - 2 := by ring
    have ex4 : (1 - 3 : ℝ) + (p - 1) = p - 3 := by ring
    have ex5 : (1 - 2 : ℝ) + (p - 2) = p - 3 := by ring
    have ex6 : (0 : ℝ) + (p - 3) = p - 3 := by ring
    have tA : ∀ {a : ℝ} {s q K : ℝ}, 0 ≤ K → |a| ≤ B * r ^ s → τ x ^ q ≤ K * r ^ q → 0 ≤ τ x ^ q →
        |a| * τ x ^ q ≤ B * K * r ^ (s + q) := fun hK ha hu hu0 => term_bd hr0 hB0 hK ha hu hu0
    -- bounds for the terms
    have T1 : |τ1 x| * τ x ^ (p - 1) ≤ B * m ^ (p - 1) * r ^ (p - 1) := by
      have := tA (hmq (p - 1)) c1 u1 (hq0 _); rwa [ex1] at this
    have T2 : |τ2 x| * τ x ^ (p - 1) ≤ B * m ^ (p - 1) * r ^ (p - 2) := by
      have := tA (hmq (p - 1)) c2 u1 (hq0 _); rwa [ex2] at this
    have T3 : |τ3 x| * τ x ^ (p - 1) ≤ B * m ^ (p - 1) * r ^ (p - 3) := by
      have := tA (hmq (p - 1)) c3 u1 (hq0 _); rwa [ex4] at this
    have BB : |τ1 x ^ 2| ≤ B * B * r ^ (0 : ℝ) := by
      rw [Real.rpow_zero, mul_one, abs_pow]; nlinarith only [c1', abs_nonneg (τ1 x)]
    have BBB : |τ1 x ^ 3| ≤ B * B * B * r ^ (0 : ℝ) := by
      rw [Real.rpow_zero, mul_one, abs_pow]
      have h0 := abs_nonneg (τ1 x)
      calc |τ1 x| ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ h0 c1' 3
        _ = _ := by ring
    have T4 : |τ1 x ^ 2| * τ x ^ (p - 2) ≤ B * B * m ^ (p - 2) * r ^ (p - 2) := by
      have := term_bd hr0 (by positivity : 0 ≤ B * B) (hmq (p - 2)) BB u2 (hq0 _); rwa [ex3] at this
    have T5 : |τ1 x * τ2 x| * τ x ^ (p - 2) ≤ B * B * m ^ (p - 2) * r ^ (p - 3) := by
      have hh : |τ1 x * τ2 x| ≤ B * B * r ^ (1 - 2 : ℝ) := by
        rw [abs_mul]
        have := mul_le_mul c1' c2 (abs_nonneg _) hB0
        nlinarith only [this]
      have := term_bd hr0 (by positivity : 0 ≤ B * B) (hmq (p - 2)) hh u2 (hq0 _); rwa [ex5] at this
    have T6 : |τ1 x ^ 3| * τ x ^ (p - 3) ≤ B * B * B * m ^ (p - 3) * r ^ (p - 3) := by
      have := term_bd hr0 (by positivity : 0 ≤ B * B * B) (hmq (p - 3)) BBB u3 (hq0 _); rwa [ex6] at this
    have hpa := abs_nonneg p
    have hpa1 := abs_nonneg (p - 1)
    have hpa2 := abs_nonneg (p - 2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 : |τ x ^ p| ≤ m ^ p * r ^ p := by rw [abs_of_nonneg (hq0 p)]; exact u0
      have : m ^ p ≤ B' := by
        have : 0 ≤ |p| * B * m ^ (p - 1) + |p| * (B * m ^ (p - 1) + |p - 1| * (B * B) * m ^ (p - 2)) +
          |p| * (B * m ^ (p - 1) + 3 * |p - 1| * (B * B) * m ^ (p - 2) + |p - 1| * |p - 2| * (B * B * B) * m ^ (p - 3)) := by
          positivity
        linarith only [this]
      calc |τ x ^ p| ≤ m ^ p * r ^ p := h0
        _ ≤ B' * r ^ p := mul_le_mul_of_nonneg_right this (r_nn p)
    · have : |g1 x| ≤ |p| * (B * m ^ (p - 1)) * r ^ (p - 1) := by
        simp only [hg1]
        calc |τ1 x * p * τ x ^ (p - 1)| = |p| * (|τ1 x| * τ x ^ (p - 1)) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hq0 (p - 1))]; ring
          _ ≤ |p| * (B * m ^ (p - 1) * r ^ (p - 1)) := mul_le_mul_of_nonneg_left T1 hpa
          _ = _ := by ring
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (r_nn _))
      have : 0 ≤ m ^ p + |p| * (B * m ^ (p - 1) + |p - 1| * (B * B) * m ^ (p - 2)) +
          |p| * (B * m ^ (p - 1) + 3 * |p - 1| * (B * B) * m ^ (p - 2) + |p - 1| * |p - 2| * (B * B * B) * m ^ (p - 3)) := by
        positivity
      linarith only [this]
    · have : |g2 x| ≤ |p| * (B * m ^ (p - 1) + |p - 1| * (B * B) * m ^ (p - 2)) * r ^ (p - 2) := by
        simp only [hg2]
        have e : |τ2 x * τ x ^ (p - 1) + (p - 1) * (τ1 x ^ 2 * τ x ^ (p - 2))| ≤
            |τ2 x| * τ x ^ (p - 1) + |p - 1| * (|τ1 x ^ 2| * τ x ^ (p - 2)) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hq0 (p - 1)), abs_mul, abs_of_nonneg (hq0 (p - 2))]
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left (e.trans (add_le_add T2 (mul_le_mul_of_nonneg_left T4 hpa1))) hpa
        calc |p| * |τ2 x * τ x ^ (p - 1) + (p - 1) * (τ1 x ^ 2 * τ x ^ (p - 2))|
            ≤ |p| * (B * m ^ (p - 1) * r ^ (p - 2) + |p - 1| * (B * B * m ^ (p - 2) * r ^ (p - 2))) := this
          _ = _ := by ring
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (r_nn _))
      have : 0 ≤ m ^ p + |p| * B * m ^ (p - 1) +
          |p| * (B * m ^ (p - 1) + 3 * |p - 1| * (B * B) * m ^ (p - 2) + |p - 1| * |p - 2| * (B * B * B) * m ^ (p - 3)) := by
        positivity
      linarith only [this]
    · have : |g3 x| ≤ |p| * (B * m ^ (p - 1) + 3 * |p - 1| * (B * B) * m ^ (p - 2) +
          |p - 1| * |p - 2| * (B * B * B) * m ^ (p - 3)) * r ^ (p - 3) := by
        simp only [hg3]
        have e : |τ3 x * τ x ^ (p - 1) + 3 * (p - 1) * (τ1 x * τ2 x) * τ x ^ (p - 2) +
            (p - 1) * (p - 2) * τ1 x ^ 3 * τ x ^ (p - 3)| ≤
            |τ3 x| * τ x ^ (p - 1) + 3 * |p - 1| * (|τ1 x * τ2 x| * τ x ^ (p - 2)) +
              |p - 1| * |p - 2| * (|τ1 x ^ 3| * τ x ^ (p - 3)) := by
          refine (abs_add_le _ _).trans ?_
          refine add_le_add ((abs_add_le _ _).trans ?_) ?_
          · refine add_le_add ?_ ?_
            · rw [abs_mul, abs_of_nonneg (hq0 (p - 1))]
            · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hq0 (p - 2)),
                abs_of_pos (by norm_num : (0 : ℝ) < 3)]
              ring_nf; exact le_refl _
          · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hq0 (p - 3))]
            ring_nf; exact le_refl _
        rw [abs_mul]
        have h3 := mul_le_mul_of_nonneg_left T3 (by norm_num : (0 : ℝ) ≤ 1)
        have h5 := mul_le_mul_of_nonneg_left T5 (by positivity : (0 : ℝ) ≤ 3 * |p - 1|)
        have h6 := mul_le_mul_of_nonneg_left T6 (by positivity : 0 ≤ |p - 1| * |p - 2|)
        have := mul_le_mul_of_nonneg_left (e.trans (add_le_add (add_le_add T3 h5) h6)) hpa
        calc |p| * |τ3 x * τ x ^ (p - 1) + 3 * (p - 1) * (τ1 x * τ2 x) * τ x ^ (p - 2) +
              (p - 1) * (p - 2) * τ1 x ^ 3 * τ x ^ (p - 3)|
            ≤ |p| * (B * m ^ (p - 1) * r ^ (p - 3) + 3 * |p - 1| * (B * B * m ^ (p - 2) * r ^ (p - 3)) +
              |p - 1| * |p - 2| * (B * B * B * m ^ (p - 3) * r ^ (p - 3))) := this
          _ = _ := by ring
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (r_nn _))
      have : 0 ≤ m ^ p + |p| * B * m ^ (p - 1) + |p| * (B * m ^ (p - 1) + |p - 1| * (B * B) * m ^ (p - 2)) := by
        positivity
      linarith only [this]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
