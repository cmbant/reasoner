module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tilde

/-!
# FIVE-U package E1, the first-derivative error of the taper (Lemma C11 (1), taper derivative clauses)

`e_bound`: `|S_1 - R_1| a ≤ C λ (a^{-4/3} + c^{-2/3} a^{-2/3})`; `eps_Delta`: `ε (a^{-2} + c^{-2/3} a^{-4/3}) =
λ (a^{-4/3} + c^{-2/3} a^{-2/3})`; the pure-real estimates `alg_D1`, `alg_D2`, `alg_D3` behind the clauses of `E1TaperDeriv`.
Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- `ε Δ = λ (a^{-4/3} + c^{-2/3} a^{-2/3})` with `ε = λ a^{2/3}` and `Δ = a^{-2} + c^{-2/3} a^{-4/3}`. -/
lemma eps_Delta {c a : ℝ} (ha : 0 < a) :
    epsA c a * (a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ)) =
      lam c * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) := by
  unfold epsA
  have h1 : a ^ (2 / 3 : ℝ) * a ^ (-2 : ℝ) = a ^ (-(4 / 3) : ℝ) := by
    rw [← Real.rpow_add ha]; norm_num
  have h2 : a ^ (2 / 3 : ℝ) * a ^ (-(4 / 3) : ℝ) = a ^ (-(2 / 3) : ℝ) := by
    rw [← Real.rpow_add ha]; norm_num
  calc lam c * a ^ (2 / 3 : ℝ) * (a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ))
      = lam c * (a ^ (2 / 3 : ℝ) * a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * (a ^ (2 / 3 : ℝ) * a ^ (-(4 / 3) : ℝ))) := by ring
    _ = _ := by rw [h1, h2]

/-- **First-derivative error of `S`** over `D : OuterTipDatum`: `|S_1 - R_1| a ≤ C λ (a^{-4/3} + c^{-2/3} a^{-2/3})`. -/
theorem e_boundOf (D : OuterTipDatum) (P : CutoffParams) : ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ t1 : ℝ → ℝ, ∀ a : ℝ,
    1 ≤ a → a ≤ kTip / 4 * c → HasDerivAt (tauHatOf D P c) (t1 (chiShOf D.toOuterStripDatum P c a)) (chiShOf D.toOuterStripDatum P c a) →
      |sj1Of D P c t1 a - rj1Of D.toOuterStripDatum P c t1 a| * a ≤
        C * (lam c * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) := by
  obtain ⟨C0, hC0, c1g, hc1g, hG⟩ := G_sharpOf D P
  obtain ⟨Cr, hCr, c1r, hc1r, hr⟩ := rho1Of_error D P
  obtain ⟨Bθ, hBθ, hth⟩ := thetaScale_jet
  have hν := P.ν0_pos
  refine ⟨Bθ * C0 + 50000 + Cr, by positivity, max (max c1g c1r) (2 / P.ν0), le_trans hc1g
    ((le_max_left _ _).trans (le_max_left _ _)), fun c hc t1 a ha hac hT => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcg, hcr⟩, hcN⟩ := hc
  have hc0 : 0 < c := by linarith [hc1g]
  have ha0 : 0 < a := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hNpos : 0 < (Nsplit P c : ℝ) := by linarith [(nsplit_ge P hcN).1]
  obtain ⟨-, h01, hb, -, -⟩ := hth (Nsplit P c : ℝ) hNpos
  obtain ⟨hb1, -, -⟩ := hb a ha0
  obtain ⟨h0, h1⟩ := h01 a
  have hGb := hG c hcg a ha
  have hrb := hr c hcr a ha hac _ hT
  obtain ⟨-, h7, -, -⟩ := airySite_close ha
  have e7 : a * a ^ (-(7 / 3) : ℝ) = a ^ (-(4 / 3) : ℝ) := by
    rw [← Real.rpow_one_add' ha0.le (by norm_num)]; norm_num
  have hp1 : 0 ≤ a ^ (-(4 / 3) : ℝ) := (Real.rpow_pos_of_pos ha0 _).le
  have hp2 : 0 ≤ c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) :=
    mul_nonneg (Real.rpow_pos_of_pos hc0 _).le (Real.rpow_pos_of_pos ha0 _).le
  set Λ := lam c * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hΛ1 : lam c * a ^ (-(4 / 3) : ℝ) ≤ Λ := by
    rw [hΛ]; nlinarith only [mul_nonneg hlam0.le hp2]
  have hΛ2 : lam c * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) ≤ Λ := by
    rw [hΛ]; nlinarith only [mul_nonneg hlam0.le hp1]
  -- decomposition
  have e : sj1Of D P c t1 a - rj1Of D.toOuterStripDatum P c t1 a = thS1 (Nsplit P c : ℝ) a * GfunOf D P c a +
      thS (Nsplit P c : ℝ) a * (lam c * (airySite1 a - airySitePhi1 a) + (lam c * airySitePhi1 a - rj1Of D.toOuterStripDatum P c t1 a)) := by
    unfold sj1Of; ring
  have hA : |lam c * (airySite1 a - airySitePhi1 a)| * a ≤ 50000 * Λ := by
    rw [abs_mul, abs_of_pos hlam0]
    have h2 : lam c * |airySite1 a - airySitePhi1 a| * a ≤ lam c * (50000 * a ^ (-(7 / 3) : ℝ)) * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hlam0.le) ha0.le
    have h3 : lam c * (50000 * a ^ (-(7 / 3) : ℝ)) * a = 50000 * (lam c * (a * a ^ (-(7 / 3) : ℝ))) := by ring
    rw [e7] at h3
    nlinarith only [h2, h3, hΛ1]
  have hB : |lam c * airySitePhi1 a - rj1Of D.toOuterStripDatum P c t1 a| * a ≤ Cr * Λ := by
    have : rj1Of D.toOuterStripDatum P c t1 a = t1 (chiShOf D.toOuterStripDatum P c a) * xj1Of D.toOuterStripDatum P c a := rfl
    rw [this]
    nlinarith only [hrb, hΛ2, hCr]
  have hC : |thS1 (Nsplit P c : ℝ) a * GfunOf D P c a| * a ≤ Bθ * C0 * Λ := by
    rw [abs_mul]
    have h2 : |thS1 (Nsplit P c : ℝ) a| * a ≤ Bθ := by
      have := mul_le_mul_of_nonneg_right hb1 ha0.le
      rwa [div_mul_cancel₀ _ ha0.ne'] at this
    calc |thS1 (Nsplit P c : ℝ) a| * |GfunOf D P c a| * a = (|thS1 (Nsplit P c : ℝ) a| * a) * |GfunOf D P c a| := by ring
      _ ≤ Bθ * (C0 * Λ) := mul_le_mul h2 hGb (abs_nonneg _) hBθ.le
      _ = Bθ * C0 * Λ := by ring
  rw [e]
  have hθ : |thS (Nsplit P c : ℝ) a * (lam c * (airySite1 a - airySitePhi1 a) + (lam c * airySitePhi1 a - rj1Of D.toOuterStripDatum P c t1 a))| ≤
      |lam c * (airySite1 a - airySitePhi1 a)| + |lam c * airySitePhi1 a - rj1Of D.toOuterStripDatum P c t1 a| := by
    rw [abs_mul, abs_of_nonneg h0]
    calc thS (Nsplit P c : ℝ) a * |lam c * (airySite1 a - airySitePhi1 a) + (lam c * airySitePhi1 a - rj1Of D.toOuterStripDatum P c t1 a)|
        ≤ 1 * |lam c * (airySite1 a - airySitePhi1 a) + (lam c * airySitePhi1 a - rj1Of D.toOuterStripDatum P c t1 a)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact abs_add_le _ _
  have h3 := abs_add_le (thS1 (Nsplit P c : ℝ) a * GfunOf D P c a)
    (thS (Nsplit P c : ℝ) a * (lam c * (airySite1 a - airySitePhi1 a) + (lam c * airySitePhi1 a - rj1Of D.toOuterStripDatum P c t1 a)))
  have h4 := mul_le_mul_of_nonneg_right (h3.trans (add_le_add le_rfl hθ)) ha0.le
  nlinarith only [h4, hA, hB, hC]

/-- **First-derivative error of `S`**, Virasoro instance of `e_boundOf`. -/
theorem e_bound (P : CutoffParams) : ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ t1 : ℝ → ℝ, ∀ a : ℝ,
    1 ≤ a → a ≤ kTip / 4 * c → HasDerivAt (tauHat P c) (t1 (chiSh P c a)) (chiSh P c a) →
      |sj1 P c t1 a - rj1 P c t1 a| * a ≤
        C * (lam c * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) := by
  obtain ⟨C, hC, c1, hc1, h⟩ := e_boundOf virasoroOuterTipDatum P
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_bounds P
  refine ⟨C, hC, max c1 c1q, hc1.trans (le_max_left _ _), fun c hc t1 a ha hac hT => ?_⟩
  have hc0 : 0 < c := by have := (le_max_right c1 c1q).trans hc; linarith [hc1q]
  have hlt := (hq c ((le_max_right _ _).trans hc) a ha).1
  have := h c ((le_max_left _ _).trans hc) t1 a ha hac
    (hT.congr_of_eventuallyEq ((show ∀ᶠ y in 𝓝 (chiSh P c a), xiStar < y from Ioi_mem_nhds hlt).mono
      fun _ hy => tauHatOf_virasoro P c hy.le))
  rwa [sj1Of_virasoro P hc0 (by linarith) t1] at this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.e_boundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e_boundOf

/-- Pure algebra for the first clause: `w t_y = 1`, `s_1 = t_X X_1 + e` gives `|w s_1/X_1 - 1| ≤ 2|t_X - t_y| + 2|e|/X_1`. -/
lemma alg_D1 {w ty tX X1 e s1 : ℝ} (hw : w * ty = 1) (hw0 : 0 < w) (hw2 : w ≤ 2) (hX : 0 < X1)
    (hs : s1 = tX * X1 + e) : |w * s1 / X1 - 1| ≤ 2 * |tX - ty| + 2 * (|e| / X1) := by
  have h : w * s1 / X1 - 1 = w * (tX - ty) + w * (e / X1) := by
    rw [hs]; field_simp; linear_combination (X1) * hw
  rw [h]
  have h1 : |w * (tX - ty)| ≤ 2 * |tX - ty| := by
    rw [abs_mul, abs_of_pos hw0]; exact mul_le_mul_of_nonneg_right hw2 (abs_nonneg _)
  have h2 : |w * (e / X1)| ≤ 2 * (|e| / X1) := by
    rw [abs_mul, abs_of_pos hw0, abs_div, abs_of_pos hX]
    exact mul_le_mul_of_nonneg_right hw2 (by positivity)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Pure algebra for the second clause (`w = 1/t_1(y)`): with `|t_2| ε ≤ Bt`, `a s_1 ≤ Cc ε`, `|s_2| a ≤ Cc s_1`. -/
lemma alg_D2 {w τ2 s1 s2 a ε Cc Bt : ℝ} (hw0 : 0 < w) (hw2 : w ≤ 2) (ha : 0 < a) (hs1 : 0 < s1) (_hε : 0 < ε)
    (hCc : 0 ≤ Cc) (_hBt : 0 ≤ Bt) (ht2 : |τ2| * ε ≤ Bt) (hs1u : a * s1 ≤ Cc * ε) (hs2 : |s2| * a ≤ Cc * s1) :
    |-(τ2 * w ^ 3) * s1 ^ 2 + w * s2| ≤ (4 * Bt * Cc + Cc) * (w * s1) / a := by
  rw [le_div_iff₀ ha]
  have h1 : |-(τ2 * w ^ 3) * s1 ^ 2 + w * s2| ≤ |τ2| * w ^ 3 * s1 ^ 2 + w * |s2| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos hw0, abs_of_pos (pow_pos hw0 3), abs_of_pos (pow_pos hs1 2)]
  have hw2' : w ^ 2 ≤ 4 := by nlinarith only [hw0, hw2]
  -- term (i)
  have hi : |τ2| * w ^ 3 * s1 ^ 2 * a ≤ 4 * Bt * Cc * (w * s1) := by
    have e1 : |τ2| * w ^ 3 * s1 ^ 2 * a = (w * s1) * (|τ2| * w ^ 2 * (a * s1)) := by ring
    rw [e1]
    have h2 : |τ2| * w ^ 2 * (a * s1) ≤ 4 * Bt * Cc := by
      calc |τ2| * w ^ 2 * (a * s1) ≤ |τ2| * 4 * (Cc * ε) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hw2' (abs_nonneg _)) hs1u (by positivity) (by positivity)
        _ = 4 * Cc * (|τ2| * ε) := by ring
        _ ≤ 4 * Cc * Bt := mul_le_mul_of_nonneg_left ht2 (by positivity)
        _ = 4 * Bt * Cc := by ring
    calc (w * s1) * (|τ2| * w ^ 2 * (a * s1)) ≤ (w * s1) * (4 * Bt * Cc) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hii : w * |s2| * a ≤ Cc * (w * s1) := by
    calc w * |s2| * a = w * (|s2| * a) := by ring
      _ ≤ w * (Cc * s1) := mul_le_mul_of_nonneg_left hs2 hw0.le
      _ = _ := by ring
  nlinarith only [mul_le_mul_of_nonneg_right h1 ha.le, hi, hii]

/-- Pure algebra for the third clause. -/
lemma alg_D3 {w τ2 τ3 s1 s2 s3 a ε Cc Bt : ℝ} (hw0 : 0 < w) (hw2 : w ≤ 2) (ha : 0 < a) (hs1 : 0 < s1) (hε : 0 < ε)
    (hCc : 0 ≤ Cc) (_hBt : 0 ≤ Bt) (ht2 : |τ2| * ε ≤ Bt) (ht3 : |τ3| * ε ^ 2 ≤ Bt) (hs1u : a * s1 ≤ Cc * ε)
    (hs2 : |s2| * a ≤ Cc * s1) (hs3 : |s3| * a ^ 2 ≤ Cc * s1) :
    |-(τ3 * w ^ 4 + 3 * τ2 * w ^ 2 * (-(τ2 * w ^ 3))) * s1 ^ 3 + 3 * (-(τ2 * w ^ 3) * (s1 * s2)) + w * s3| ≤
      (Cc ^ 2 * (8 * Bt + 48 * Bt ^ 2) + 12 * Cc ^ 2 * Bt + Cc) * (w * s1) / a ^ 2 := by
  have ha2 : 0 < a ^ 2 := by positivity
  rw [le_div_iff₀ ha2]
  have hw2' : w ^ 2 ≤ 4 := by nlinarith only [hw0, hw2]
  have hw3' : w ^ 3 ≤ 8 := by nlinarith only [hw0, hw2, hw2']
  have hw4' : w ^ 4 ≤ 16 := by nlinarith only [hw0, hw2, hw3']
  have hw0' : 0 ≤ w := hw0.le
  have hts : 0 ≤ s1 := hs1.le
  have hs1a : 0 ≤ a * s1 := by positivity
  -- rewriting the expression
  have e : -(τ3 * w ^ 4 + 3 * τ2 * w ^ 2 * (-(τ2 * w ^ 3))) * s1 ^ 3 + 3 * (-(τ2 * w ^ 3) * (s1 * s2)) + w * s3 =
      (-τ3 * w ^ 4 + 3 * τ2 ^ 2 * w ^ 5) * s1 ^ 3 + (-(3 * τ2 * w ^ 3) * (s1 * s2)) + w * s3 := by ring
  rw [e]
  have h1 : |(-τ3 * w ^ 4 + 3 * τ2 ^ 2 * w ^ 5) * s1 ^ 3 + (-(3 * τ2 * w ^ 3) * (s1 * s2)) + w * s3| ≤
      (|τ3| * w ^ 4 + 3 * τ2 ^ 2 * w ^ 5) * s1 ^ 3 + 3 * |τ2| * w ^ 3 * (s1 * |s2|) + w * |s3| := by
    refine (abs_add_le _ _).trans ?_
    refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_
    · rw [abs_mul, abs_of_pos (pow_pos hs1 3)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos (pow_pos hw0 4), abs_of_pos (pow_pos hw0 5)]
      have : |τ2 ^ 2| = τ2 ^ 2 := abs_of_nonneg (sq_nonneg _)
      norm_num [this]
    · rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos hs1, abs_of_pos (pow_pos hw0 3)]
      norm_num
    · rw [abs_mul, abs_of_pos hw0]
  -- bounds of the three terms (multiplied by a²)
  have hss : (a * s1) ^ 2 ≤ (Cc * ε) ^ 2 := pow_le_pow_left₀ hs1a hs1u 2
  have hA : (|τ3| * w ^ 4 + 3 * τ2 ^ 2 * w ^ 5) * s1 ^ 3 * a ^ 2 ≤ Cc ^ 2 * (8 * Bt + 48 * Bt ^ 2) * (w * s1) := by
    have e1 : (|τ3| * w ^ 4 + 3 * τ2 ^ 2 * w ^ 5) * s1 ^ 3 * a ^ 2 =
        (w * s1) * ((|τ3| * w ^ 3 + 3 * τ2 ^ 2 * w ^ 4) * (a * s1) ^ 2) := by ring
    rw [e1]
    have h2 : (|τ3| * w ^ 3 + 3 * τ2 ^ 2 * w ^ 4) * (a * s1) ^ 2 ≤ Cc ^ 2 * (8 * Bt + 48 * Bt ^ 2) := by
      have h3 : |τ3| * w ^ 3 + 3 * τ2 ^ 2 * w ^ 4 ≤ 8 * |τ3| + 48 * τ2 ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hw3' (abs_nonneg τ3), mul_le_mul_of_nonneg_left hw4' (sq_nonneg τ2)]
      have h4 : (8 * |τ3| + 48 * τ2 ^ 2) * (Cc * ε) ^ 2 ≤ Cc ^ 2 * (8 * Bt + 48 * Bt ^ 2) := by
        have h5 : (|τ2| * ε) ^ 2 ≤ Bt ^ 2 := pow_le_pow_left₀ (by positivity) ht2 2
        have e2 : (8 * |τ3| + 48 * τ2 ^ 2) * (Cc * ε) ^ 2 =
            Cc ^ 2 * (8 * (|τ3| * ε ^ 2) + 48 * (|τ2| * ε) ^ 2) := by
          have : τ2 ^ 2 = |τ2| ^ 2 := (sq_abs τ2).symm
          rw [this]; ring
        rw [e2]
        exact mul_le_mul_of_nonneg_left (by linarith only [ht3, h5]) (by positivity)
      calc (|τ3| * w ^ 3 + 3 * τ2 ^ 2 * w ^ 4) * (a * s1) ^ 2 ≤ (8 * |τ3| + 48 * τ2 ^ 2) * (Cc * ε) ^ 2 :=
            mul_le_mul h3 hss (by positivity) (by positivity)
        _ ≤ _ := h4
    calc (w * s1) * ((|τ3| * w ^ 3 + 3 * τ2 ^ 2 * w ^ 4) * (a * s1) ^ 2) ≤ (w * s1) * (Cc ^ 2 * (8 * Bt + 48 * Bt ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hB : 3 * |τ2| * w ^ 3 * (s1 * |s2|) * a ^ 2 ≤ 12 * Cc ^ 2 * Bt * (w * s1) := by
    have e1 : 3 * |τ2| * w ^ 3 * (s1 * |s2|) * a ^ 2 = (w * s1) * (3 * |τ2| * w ^ 2 * ((|s2| * a) * a)) := by ring
    rw [e1]
    have h2 : (|s2| * a) * a ≤ Cc * s1 * a := mul_le_mul_of_nonneg_right hs2 ha.le
    have h3 : Cc * s1 * a ≤ Cc * (Cc * ε) := by nlinarith only [hs1u, hCc]
    have h4 : 3 * |τ2| * w ^ 2 * ((|s2| * a) * a) ≤ 12 * Cc ^ 2 * Bt := by
      calc 3 * |τ2| * w ^ 2 * ((|s2| * a) * a) ≤ 3 * |τ2| * 4 * (Cc * (Cc * ε)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hw2' (by positivity)) (h2.trans h3) (by positivity) (by positivity)
        _ = 12 * Cc ^ 2 * (|τ2| * ε) := by ring
        _ ≤ 12 * Cc ^ 2 * Bt := mul_le_mul_of_nonneg_left ht2 (by positivity)
    calc (w * s1) * (3 * |τ2| * w ^ 2 * ((|s2| * a) * a)) ≤ (w * s1) * (12 * Cc ^ 2 * Bt) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  have hC : w * |s3| * a ^ 2 ≤ Cc * (w * s1) := by
    calc w * |s3| * a ^ 2 = w * (|s3| * a ^ 2) := by ring
      _ ≤ w * (Cc * s1) := mul_le_mul_of_nonneg_left hs3 hw0.le
      _ = _ := by ring
  nlinarith only [mul_le_mul_of_nonneg_right h1 ha2.le, hA, hB, hC]

/-- Weighted bounds `|t_2| ε ≤ B(1 + K²)`, `|t_3| ε² ≤ B(1 + K³)` at a point at distance `≥ ε/K` from `ξ_*`. -/
lemma t23_bound {c ε K B z t2 t3 : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 ≤ K) (hcε : 1 ≤ c * ε)
    (hB : 0 ≤ B) (hr : K⁻¹ * ε ≤ z - xiStar) (h2 : |t2| ≤ B * (1 + c⁻¹ * ((z - xiStar) ^ 2)⁻¹))
    (h3 : |t3| ≤ B * (1 + c⁻¹ * ((z - xiStar) ^ 3)⁻¹)) :
    |t2| * ε ≤ B * (1 + K ^ 2) ∧ |t3| * ε ^ 2 ≤ B * (1 + K ^ 3) := by
  obtain ⟨a2, a3⟩ := t_aux hc hε hK hr hcε
  constructor
  · calc |t2| * ε ≤ B * (1 + c⁻¹ * ((z - xiStar) ^ 2)⁻¹) * ε := mul_le_mul_of_nonneg_right h2 hε.le
      _ = B * (ε + c⁻¹ * ((z - xiStar) ^ 2)⁻¹ * ε) := by ring
      _ ≤ B * (1 + K ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [hε1, a2]) hB
  · have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε1, hε]
    calc |t3| * ε ^ 2 ≤ B * (1 + c⁻¹ * ((z - xiStar) ^ 3)⁻¹) * ε ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = B * (ε ^ 2 + c⁻¹ * ((z - xiStar) ^ 3)⁻¹ * ε ^ 2) := by ring
      _ ≤ B * (1 + K ^ 3) := mul_le_mul_of_nonneg_left (by linarith only [hε2, a3]) hB

/-- Mean value bound for `t_1 = τ̂'` between two points at distance `≥ ε/K` from `ξ_*` inside the window:
`|t_1(x) - t_1(y)| ε ≤ B (1 + K²) |x - y|`. -/
lemma t1_lip {c ε K B Kw : ℝ} {τ t1 t2 t3 : ℝ → ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 ≤ K)
    (hcε : 1 ≤ c * ε) (hB : 0 ≤ B) (hch : ∀ x : ℝ, xiStar < x → Ch τ t1 t2 t3 x)
    (hwin : ∀ x : ℝ, xiStar + Kw / c < x → x ≤ xiStar + 1 →
      |t2 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 2)⁻¹) ∧ |t3 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 3)⁻¹))
    (hKw : 0 ≤ Kw) {x y : ℝ} (hx : xiStar + Kw / c < x) (hx1 : x ≤ xiStar + 1) (hxr : K⁻¹ * ε ≤ x - xiStar)
    (hy : xiStar + Kw / c < y) (hy1 : y ≤ xiStar + 1) (hyr : K⁻¹ * ε ≤ y - xiStar) :
    |t1 x - t1 y| * ε ≤ B * (1 + K ^ 2) * |x - y| := by
  have hcv : Convex ℝ (uIcc x y) := convex_uIcc x y
  have hz : ∀ z ∈ uIcc x y, xiStar + Kw / c < z ∧ z ≤ xiStar + 1 ∧ K⁻¹ * ε ≤ z - xiStar := by
    intro z hz
    rw [mem_uIcc] at hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
  have hbound : ∀ z ∈ uIcc x y, ‖t2 z‖ ≤ B * (1 + K ^ 2) / ε := by
    intro z hzz
    obtain ⟨h1, h2, h3⟩ := hz z hzz
    obtain ⟨w2, w3⟩ := hwin z h1 h2
    obtain ⟨b2, -⟩ := t23_bound hc hε hε1 hK hcε hB h3 w2 w3
    rw [Real.norm_eq_abs, le_div_iff₀ hε]
    exact b2
  have hder : ∀ z ∈ uIcc x y, HasDerivWithinAt t1 (t2 z) (uIcc x y) z := by
    intro z hzz
    obtain ⟨h1, -, -⟩ := hz z hzz
    have : xiStar < z := by
      have : 0 ≤ Kw / c := by positivity
      linarith
    exact (hch z this).2.1.hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound hcv right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have h2 := mul_le_mul_of_nonneg_right h hε.le
  have e : B * (1 + K ^ 2) / ε * |x - y| * ε = B * (1 + K ^ 2) * |x - y| := by field_simp
  rw [e] at h2
  exact h2

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
