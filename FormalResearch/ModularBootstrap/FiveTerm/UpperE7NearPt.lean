module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7NearEnv
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7NearTau
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7NearW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7AiryGeom
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Sites
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7SiteData

/-!
# FIVE-U package E7, part 67: the pointwise bound of the near-site integrand on an Airy cell (E7.9b)

For `x` in the `σ̂`-preimage of the Airy cell of `a_n` (`2 ≤ n ≤ N`) and a site `m ∈ {n-1, n, n+1}` (`2 ≤ m ≤ N`), off the site,
`‖W(-κσ̂(x))‖ · C_n · nearN(ε'_m, x - χ̃_m) · σ̂'(x) ≤ K (λ p² + λ√λ p + λ²)`, `p = n^{-1/3}` (`near_pt`).
The central site (`m = n`) uses `‖W‖ ≲ p λ^{-2}(d² + ε'²)` (`wtip_cell_bound`, `σ̂` bi-Lipschitz) against `ε'² + ε'²/(|d|+ε')`
(`self_alg`: `(d²+ε'²) nearN ≤ 2 ε'² (|d|+ε')`); the neighbours use `|x - χ̃_m| ≳ λ p` from the Airy-cell distance
(`airy_cell_far`, `nbr_alg`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.Special

theorem nearN_prod_le {t e : ℝ} (ht : 0 ≤ t) (he : 0 < e) (hte : t + e ≤ 1) :
    (t ^ 2 + e ^ 2) * (e ^ 2 + e ^ 2 / (t + e)) ≤ 2 * e ^ 2 * (t + e) := by
  have hs : 0 < t + e := by linarith
  have h1 : (t ^ 2 + e ^ 2) ≤ (t + e) ^ 2 := by nlinarith
  have h2 : (t ^ 2 + e ^ 2) * (e ^ 2 / (t + e)) ≤ (t + e) ^ 2 * (e ^ 2 / (t + e)) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : (t + e) ^ 2 * (e ^ 2 / (t + e)) = e ^ 2 * (t + e) := by field_simp
  have h4 : (t ^ 2 + e ^ 2) * e ^ 2 ≤ (t + e) ^ 2 * e ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
  have h5 : (t + e) ^ 2 * e ^ 2 ≤ (t + e) * e ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hte (mul_nonneg hs.le (sq_nonneg e))]
  nlinarith [h2, h3, h4, h5]

theorem self_alg {W e t p L R σ Kw κ Bd Cn E : ℝ}
    (hKw : 0 ≤ Kw) (hκ : 0 < κ) (hBd : 0 ≤ Bd) (hCn : 0 ≤ Cn) (hE : 0 ≤ E)
    (hp0 : 0 < p) (hL : 0 < L) (hW0 : 0 ≤ W) (hWb : W * L ^ 2 ≤ Kw * κ ^ 2 * Bd ^ 2 * p * (t ^ 2 + e ^ 2))
    (ht0 : 0 ≤ t) (he0 : 0 < e) (hts : t ≤ 12 * L * p / κ) (hw : 12 * L * p / κ ≤ 1 / 2) (he8 : e ≤ 1 / 8)
    (heE : e ^ 2 ≤ E * L ^ 3) (heR : e ≤ √E * R) (hR : 0 ≤ R)
    (hσ0 : 0 ≤ σ) (hσ : σ * L ≤ Bd) :
    W * (Cn * (e ^ 2 + e ^ 2 / (t + e))) * σ ≤
      (24 * Kw * κ * Bd ^ 3 * Cn * E) * (L * p ^ 2) + (2 * Kw * κ ^ 2 * Bd ^ 3 * Cn * E * √E) * (R * p) := by
  have hte : t + e ≤ 1 := by linarith
  have hs : 0 < t + e := by linarith
  have hQ := nearN_prod_le ht0 he0 hte
  have hte2 : t + e ≤ 12 * L * p / κ + √E * R := add_le_add hts heR
  have hL3 : 0 < L ^ 3 := by positivity
  -- (t²+e²)·nearN ≤ 2 E L³ (12 L p/κ + √E R)
  have hQ2 : (t ^ 2 + e ^ 2) * (e ^ 2 + e ^ 2 / (t + e)) ≤ 2 * (E * L ^ 3) * (12 * L * p / κ + √E * R) := by
    calc _ ≤ 2 * e ^ 2 * (t + e) := hQ
      _ ≤ 2 * (E * L ^ 3) * (t + e) := by gcongr
      _ ≤ _ := by gcongr
  have hN0 : 0 ≤ e ^ 2 + e ^ 2 / (t + e) := by positivity
  -- (W σ) L³ ≤ Kw κ² Bd³ p (t²+e²)
  have hWσ : (W * σ) * L ^ 3 ≤ Kw * κ ^ 2 * Bd ^ 3 * p * (t ^ 2 + e ^ 2) := by
    have h1 : (W * L ^ 2) * (σ * L) ≤ (Kw * κ ^ 2 * Bd ^ 2 * p * (t ^ 2 + e ^ 2)) * Bd :=
      mul_le_mul hWb hσ (by positivity) (by positivity)
    have e1 : (W * σ) * L ^ 3 = (W * L ^ 2) * (σ * L) := by ring
    rw [e1]; nlinarith only [h1]
  have hmain : (W * (Cn * (e ^ 2 + e ^ 2 / (t + e))) * σ) * L ^ 3 ≤
      Cn * (Kw * κ ^ 2 * Bd ^ 3 * p * (2 * (E * L ^ 3) * (12 * L * p / κ + √E * R))) := by
    have e1 : (W * (Cn * (e ^ 2 + e ^ 2 / (t + e))) * σ) * L ^ 3 = Cn * (((W * σ) * L ^ 3) * (e ^ 2 + e ^ 2 / (t + e))) := by ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ hCn
    calc ((W * σ) * L ^ 3) * (e ^ 2 + e ^ 2 / (t + e)) ≤ (Kw * κ ^ 2 * Bd ^ 3 * p * (t ^ 2 + e ^ 2)) * (e ^ 2 + e ^ 2 / (t + e)) :=
          mul_le_mul_of_nonneg_right hWσ hN0
      _ = Kw * κ ^ 2 * Bd ^ 3 * p * ((t ^ 2 + e ^ 2) * (e ^ 2 + e ^ 2 / (t + e))) := by ring
      _ ≤ Kw * κ ^ 2 * Bd ^ 3 * p * (2 * (E * L ^ 3) * (12 * L * p / κ + √E * R)) :=
          mul_le_mul_of_nonneg_left hQ2 (by positivity)
  have e2 : Cn * (Kw * κ ^ 2 * Bd ^ 3 * p * (2 * (E * L ^ 3) * (12 * L * p / κ + √E * R))) =
      ((24 * Kw * κ * Bd ^ 3 * Cn * E) * (L * p ^ 2) + (2 * Kw * κ ^ 2 * Bd ^ 3 * Cn * E * √E) * (R * p)) * L ^ 3 := by
    field_simp; ring
  rw [e2] at hmain
  exact le_of_mul_le_mul_right hmain hL3

theorem nbr_alg {W e t tn en p L σ Kw κ Bd Cn E : ℝ}
    (hKw : 0 ≤ Kw) (hκ : 0 < κ) (hBd : 0 < Bd) (hCn : 0 ≤ Cn) (hE : 0 ≤ E)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hL : 0 < L) (hL1 : L ≤ 1) (hW0 : 0 ≤ W)
    (hWb : W * L ^ 2 ≤ Kw * κ ^ 2 * Bd ^ 2 * p * (tn ^ 2 + en ^ 2))
    (htn0 : 0 ≤ tn) (htn : tn ≤ 12 * L * p / κ) (hen : en ^ 2 ≤ E * L ^ 3)
    (he0 : 0 < e) (heE : e ^ 2 ≤ E * L ^ 3) (ht : 2 * L * p ≤ t * (5 * κ * Bd)) (ht0 : 0 < t)
    (hσ0 : 0 ≤ σ) (hσ : σ * L ≤ Bd) :
    W * (Cn * (e ^ 2 + e ^ 2 / (t + e))) * σ ≤
      (Kw * Bd ^ 3 * Cn * (144 * E + 144 * (5 * κ * Bd * E / 2))) * (L * p ^ 2) +
        (Kw * Bd ^ 3 * Cn * (κ ^ 2 * E ^ 2 + κ ^ 2 * E * (5 * κ * Bd * E / 2))) * L ^ 2 := by
  set c : ℝ := 5 * κ * Bd * E / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hLp : 0 < L * p := by positivity
  -- U = W σ
  have hU : (W * σ) * L ≤ Kw * Bd ^ 3 * p * (144 * p ^ 2 + κ ^ 2 * E * L) := by
    have h1 : (W * L ^ 2) * (σ * L) ≤ (Kw * κ ^ 2 * Bd ^ 2 * p * (tn ^ 2 + en ^ 2)) * Bd :=
      mul_le_mul hWb hσ (by positivity) (by positivity)
    have h2 : tn ^ 2 ≤ (12 * L * p / κ) ^ 2 := pow_le_pow_left₀ htn0 htn 2
    have h3 : tn ^ 2 + en ^ 2 ≤ L ^ 2 * (144 * p ^ 2 / κ ^ 2 + E * L) := by
      have : (12 * L * p / κ) ^ 2 = L ^ 2 * (144 * p ^ 2 / κ ^ 2) := by field_simp; ring
      nlinarith only [h2, hen, this]
    have h4 : (Kw * κ ^ 2 * Bd ^ 2 * p * (tn ^ 2 + en ^ 2)) * Bd ≤
        (Kw * κ ^ 2 * Bd ^ 2 * p * (L ^ 2 * (144 * p ^ 2 / κ ^ 2 + E * L))) * Bd :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hBd.le
    have e1 : (Kw * κ ^ 2 * Bd ^ 2 * p * (L ^ 2 * (144 * p ^ 2 / κ ^ 2 + E * L))) * Bd =
        (Kw * Bd ^ 3 * p * (144 * p ^ 2 + κ ^ 2 * E * L)) * L ^ 2 := by field_simp
    have e2 : (W * σ) * L * L ^ 2 = (W * L ^ 2) * (σ * L) := by ring
    have : ((W * σ) * L) * L ^ 2 ≤ (Kw * Bd ^ 3 * p * (144 * p ^ 2 + κ ^ 2 * E * L)) * L ^ 2 := by
      rw [e2]; linarith only [h1, h4, e1]
    exact le_of_mul_le_mul_right this (by positivity)
  -- N p
  have hN : (e ^ 2 + e ^ 2 / (t + e)) * p ≤ E * L ^ 3 * p + c * L ^ 2 := by
    have hts : 0 < t + e := by linarith
    have h1 : e ^ 2 / (t + e) ≤ e ^ 2 / t := div_le_div_of_nonneg_left (sq_nonneg e) ht0 (by linarith)
    have h2 : e ^ 2 / t ≤ (E * L ^ 3) / t := div_le_div_of_nonneg_right heE ht0.le
    have h3 : (E * L ^ 3) / t * p ≤ c * L ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ht0, hc]
      have : E * L ^ 3 * p * (5 * κ * Bd) ≥ 0 := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ E * L ^ 2), ht]
    have h4 : (e ^ 2 + e ^ 2 / (t + e)) * p ≤ (E * L ^ 3 + (E * L ^ 3) / t) * p :=
      mul_le_mul_of_nonneg_right (add_le_add heE (h1.trans h2)) hp0.le
    nlinarith only [h4, h3]
  have hN0 : 0 ≤ e ^ 2 + e ^ 2 / (t + e) := by positivity
  have hU0 : 0 ≤ W * σ := mul_nonneg hW0 hσ0
  have hprod : ((W * σ) * (e ^ 2 + e ^ 2 / (t + e))) * (L * p) ≤
      (Kw * Bd ^ 3 * p * (144 * p ^ 2 + κ ^ 2 * E * L)) * (E * L ^ 3 * p + c * L ^ 2) := by
    have := mul_le_mul hU hN (by positivity) (by positivity)
    have e1 : ((W * σ) * (e ^ 2 + e ^ 2 / (t + e))) * (L * p) = ((W * σ) * L) * ((e ^ 2 + e ^ 2 / (t + e)) * p) := by ring
    rw [e1]; exact this
  have hrhs : (Kw * Bd ^ 3 * p * (144 * p ^ 2 + κ ^ 2 * E * L)) * (E * L ^ 3 * p + c * L ^ 2) =
      (Kw * Bd ^ 3 * (144 * p ^ 2 + κ ^ 2 * E * L) * (E * L ^ 2 * p + c * L)) * (L * p) := by ring
  rw [hrhs] at hprod
  have h6 := le_of_mul_le_mul_right hprod hLp
  have e3 : W * (Cn * (e ^ 2 + e ^ 2 / (t + e))) * σ = Cn * ((W * σ) * (e ^ 2 + e ^ 2 / (t + e))) := by ring
  rw [e3]
  have h7 : Cn * ((W * σ) * (e ^ 2 + e ^ 2 / (t + e))) ≤ Cn * (Kw * Bd ^ 3 * (144 * p ^ 2 + κ ^ 2 * E * L) * (E * L ^ 2 * p + c * L)) :=
    mul_le_mul_of_nonneg_left h6 hCn
  refine h7.trans ?_
  have hLp2 : L ^ 2 * p ^ 3 ≤ L * p ^ 2 := by
    have : L * p ≤ 1 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ L * p ^ 2)]
  have hLp3 : L ^ 3 * p ≤ L ^ 2 := by
    have : L * p ≤ 1 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ L ^ 2)]
  have hK : 0 ≤ Cn * (Kw * Bd ^ 3) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hLp2 (mul_nonneg hK hE), mul_le_mul_of_nonneg_left hLp3 (mul_nonneg hK (mul_nonneg (sq_nonneg κ) (mul_nonneg hE hE)))]

lemma comb_final1 {A B Kb1 Kb2 X Y Z : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h1 : 0 ≤ Kb1) (h2 : 0 ≤ Kb2)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) : A * X + B * Y ≤ (A + B + Kb1 + Kb2) * (X + Y + Z) := by
  nlinarith [mul_nonneg hA hY, mul_nonneg hA hZ, mul_nonneg hB hX, mul_nonneg hB hZ, mul_nonneg h1 hX, mul_nonneg h1 hY,
    mul_nonneg h1 hZ, mul_nonneg h2 hX, mul_nonneg h2 hY, mul_nonneg h2 hZ]

lemma comb_final2 {A B Kb1 Kb2 X Y Z : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h1 : 0 ≤ Kb1) (h2 : 0 ≤ Kb2)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) : Kb1 * X + Kb2 * Z ≤ (A + B + Kb1 + Kb2) * (X + Y + Z) := by
  nlinarith [mul_nonneg hA hY, mul_nonneg hA hZ, mul_nonneg hA hX, mul_nonneg hB hX, mul_nonneg hB hZ, mul_nonneg hB hY,
    mul_nonneg h1 hY, mul_nonneg h1 hZ, mul_nonneg h2 hX, mul_nonneg h2 hY]

theorem near_pt (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce Cs Cn : ℝ) (hCs : 0 ≤ Cs) (hCn : 0 ≤ Cn) :
    ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      ∀ d : ℝ, |d| ≤ 1 / 100 → ∀ n : ℕ, 2 ≤ n → n ≤ Nsplit P.toCutoffParams c →
      ∀ x : ℝ, xiStar ≤ x → x ≤ xsplit P.toCutoffParams c →
      AiryCell n (kappaComb * sigmaHat P.toCutoffParams c x) →
      (∀ k : ℕ, 1 ≤ k → -(kappaComb * sigmaHat P.toCutoffParams c x) ≠ airyZero k) →
      ∀ m : ℕ, 2 ≤ m → m ≤ Nsplit P.toCutoffParams c → (m = n ∨ m + 1 = n ∨ m = n + 1) →
        x ≠ chiTilde P.toCutoffParams c (m : ℝ) →
        ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ *
          (Cn * nearN (epsPrime P c m) (x - chiTilde P.toCutoffParams c (m : ℝ))) *
          deriv (sigmaHat P.toCutoffParams c) x ≤
        K * (lam c * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + lam c * √(lam c) * (n : ℝ) ^ (-(1 / 3) : ℝ) + lam c ^ 2) := by
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := hν
  have hκ := kappaComb_pos
  obtain ⟨K1, c1w, hK1, hc1w, hW⟩ := wtip_cell_bound P hν Ce Cs hCs
  obtain ⟨Bd, c1b, hBd1, hc1b, hbil⟩ := sigmaHat_bilip P.toCutoffParams hν'
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  obtain ⟨c1u, hc1u, hU⟩ := uSite_eq_chart P.toCutoffParams hν'
  obtain ⟨c1l, hc1l, hlam⟩ := lam_le_of_large (ε := kappaComb / 24) (by positivity)
  have hBd0 : 0 < Bd := by linarith
  have hKA : 0 ≤ 24 * K1 * kappaComb * Bd ^ 3 * Cn * E := by positivity
  have hKB : 0 ≤ 2 * K1 * kappaComb ^ 2 * Bd ^ 3 * Cn * E * √E := by positivity
  have hKb1 : 0 ≤ K1 * Bd ^ 3 * Cn * (144 * E + 144 * (5 * kappaComb * Bd * E / 2)) := by positivity
  have hKb2 : 0 ≤ K1 * Bd ^ 3 * Cn * (kappaComb ^ 2 * E ^ 2 + kappaComb ^ 2 * E * (5 * kappaComb * Bd * E / 2)) := by positivity
  refine ⟨24 * K1 * kappaComb * Bd ^ 3 * Cn * E + 2 * K1 * kappaComb ^ 2 * Bd ^ 3 * Cn * E * √E +
      K1 * Bd ^ 3 * Cn * (144 * E + 144 * (5 * kappaComb * Bd * E / 2)) +
      K1 * Bd ^ 3 * Cn * (kappaComb ^ 2 * E ^ 2 + kappaComb ^ 2 * E * (5 * kappaComb * Bd * E / 2)),
    max (max (max c1w c1b) (max c1s c1u)) (max c1l 1), by positivity, le_max_of_le_right (le_max_right _ _), ?_⟩
  intro c hc hH hdisp d hd n hn hnN x hx1 hx2 hcell hne m hm2 hmN hmn hxm
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcw, hcb⟩, hcs, hcu⟩, hcl, hc1⟩ := hc
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := lam_pos7 hc0
  have hLk : lam c ≤ kappaComb / 24 := hlam c hcl
  obtain ⟨hL1, hdata⟩ := hsd c hcs hH.1 hH.2.1 hH.2.2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp0 : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hp1 : (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hXs : xsplit P.toCutoffParams c ≤ xiStar + 1 := (hdata (Nsplit P.toCutoffParams c) (by omega) (by omega)).1.2
  have hxI : x ∈ Icc xiStar (xiStar + 1) := ⟨hx1, hx2.trans hXs⟩
  have hsite : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 1) ∧
      kappaComb * sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (k : ℝ)) = |airyZero k| := by
    intro k hk hkN
    refine ⟨(hdata k hk (by omega)).1, ?_⟩
    have h1 := hU c hcu k hk (by omega)
    have h2 : uSite P.toCutoffParams c k = airyZero k := by unfold uSite; exact if_pos hkN
    rw [h2] at h1
    rw [abs_of_neg (airyZero_neg k)]; linarith
  obtain ⟨hbl, hder⟩ := hbil c hcb
  have hdsig : ∀ t ∈ Icc xiStar (xiStar + 1), 0 ≤ deriv (sigmaHat P.toCutoffParams c) t ∧
      deriv (sigmaHat P.toCutoffParams c) t * lam c ≤ Bd := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hder t ht
    have hd := h1.deriv
    rw [hd]
    refine ⟨by
      have : 0 < 1 / (4 * lam c) := by positivity
      linarith, ?_⟩
    rw [div_mul_cancel₀ _ hl0.ne']
    have := (div_le_div_iff_of_pos_right hl0).1 h3
    exact this
  have hdx := hdsig x hxI
  have hsn := hsite n hn hnN
  -- data at the central site
  obtain ⟨-, -, he0n, he8n, heEn, -⟩ := hdata n hn (by omega)
  set ds := deriv (sigmaHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (n : ℝ)) with hds
  have hdsn := hdsig _ hsn.1
  have heU : epsU P c n = kappaComb * (ds * epsPrime P c n) := by
    unfold epsU; rw [if_pos ⟨hn, by omega⟩]
  set v := kappaComb * sigmaHat P.toCutoffParams c x with hv
  set tn := |x - chiTilde P.toCutoffParams c (n : ℝ)| with htn
  have hΔ := hbl x hxI _ hsn.1
  have hvn : v - |airyZero n| = kappaComb * (sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (n : ℝ))) := by
    rw [hv, ← hsn.2]; ring
  have hcn := airy_cell_near hn hcell
  have htn12 : tn ≤ 12 * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb := by
    have h1 := hΔ.1
    have h2 : |sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (n : ℝ))| ≤
        3 * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb := by
      rw [le_div_iff₀ hκ]
      have : |v - (|airyZero n|)| = kappaComb * |sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (n : ℝ))| := by
        rw [hvn, abs_mul, abs_of_pos hκ]
      nlinarith only [this, hcn]
    rw [le_div_iff₀ hκ] at h2 ⊢
    nlinarith only [mul_le_mul_of_nonneg_right h1 hκ.le, mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 4 * lam c)]
  -- W bound
  have hWb := hW c hcw hH hdisp d hd n hn hnN v hcell hne
  have hWL : ‖Wtip P c d ((-v : ℝ) : ℂ)‖ * lam c ^ 2 ≤
      K1 * kappaComb ^ 2 * Bd ^ 2 * (n : ℝ) ^ (-(1 / 3) : ℝ) * (tn ^ 2 + epsPrime P c n ^ 2) := by
    have hA : (v - |airyZero n|) ^ 2 * lam c ^ 2 ≤ kappaComb ^ 2 * Bd ^ 2 * tn ^ 2 := by
      have h1 : |sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (n : ℝ))| * lam c ≤ Bd * tn := by
        have := hΔ.2
        have h2 := mul_le_mul_of_nonneg_right hΔ.2 hl0.le
        have e : Bd / lam c * tn * lam c = Bd * tn := by field_simp
        linarith [h2, e]
      have h3 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, sq_abs] at h3
      rw [hvn]
      nlinarith only [h3, hκ]
    have hB : epsU P c n ^ 2 * lam c ^ 2 ≤ kappaComb ^ 2 * Bd ^ 2 * epsPrime P c n ^ 2 := by
      rw [heU]
      have h1 : ds * lam c * epsPrime P c n ≤ Bd * epsPrime P c n := mul_le_mul_of_nonneg_right hdsn.2 he0n.le
      have h2 := pow_le_pow_left₀ (by have := hdsn.1; positivity) h1 2
      have e : (kappaComb * (ds * epsPrime P c n)) ^ 2 * lam c ^ 2 = kappaComb ^ 2 * (ds * lam c * epsPrime P c n) ^ 2 := by ring
      rw [e]
      nlinarith only [h2, hκ]
    have hp := (n : ℝ) ^ (-(1 / 3) : ℝ)
    calc ‖Wtip P c d ((-v : ℝ) : ℂ)‖ * lam c ^ 2 ≤
          K1 * (n : ℝ) ^ (-(1 / 3) : ℝ) * ((v - |airyZero n|) ^ 2 + epsU P c n ^ 2) * lam c ^ 2 :=
          mul_le_mul_of_nonneg_right hWb (by positivity)
      _ = K1 * (n : ℝ) ^ (-(1 / 3) : ℝ) * ((v - |airyZero n|) ^ 2 * lam c ^ 2 + epsU P c n ^ 2 * lam c ^ 2) := by ring
      _ ≤ K1 * (n : ℝ) ^ (-(1 / 3) : ℝ) * (kappaComb ^ 2 * Bd ^ 2 * tn ^ 2 + kappaComb ^ 2 * Bd ^ 2 * epsPrime P c n ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
      _ = _ := by ring
  have hw : 12 * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb ≤ 1 / 2 := by
    rw [div_le_iff₀ hκ]
    nlinarith only [hLk, hp0, hp1, hl0, hκ, mul_le_mul_of_nonneg_left hp1 hl0.le]
  have hR : 0 ≤ lam c * √(lam c) := by positivity
  have hX : 0 ≤ lam c * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 := by positivity
  have hY : 0 ≤ lam c * √(lam c) * (n : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
  have hZ : 0 ≤ lam c ^ 2 := by positivity
  have hnb : (m = n + 1 ∨ m + 1 = n) →
      ‖Wtip P c d ((-v : ℝ) : ℂ)‖ * (Cn * nearN (epsPrime P c m) (x - chiTilde P.toCutoffParams c (m : ℝ))) *
        deriv (sigmaHat P.toCutoffParams c) x ≤
      (24 * K1 * kappaComb * Bd ^ 3 * Cn * E + 2 * K1 * kappaComb ^ 2 * Bd ^ 3 * Cn * E * √E +
      K1 * Bd ^ 3 * Cn * (144 * E + 144 * (5 * kappaComb * Bd * E / 2)) +
      K1 * Bd ^ 3 * Cn * (kappaComb ^ 2 * E ^ 2 + kappaComb ^ 2 * E * (5 * kappaComb * Bd * E / 2))) *
        (lam c * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + lam c * √(lam c) * (n : ℝ) ^ (-(1 / 3) : ℝ) + lam c ^ 2) := by
    intro hmn'
    have hxm0 : 0 < |x - chiTilde P.toCutoffParams c (m : ℝ)| := abs_pos.2 (sub_ne_zero.2 hxm)
    obtain ⟨-, -, he0m, he8m, heEm, -⟩ := hdata m hm2 (by omega)
    have hsm := hsite m hm2 hmN
    have hfar := airy_cell_far hn hcell (k := m) (by omega) hmn'
    have hΔm := (hbl x hxI _ hsm.1).2
    have hvm : -v - airyZero m = -(kappaComb * (sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (m : ℝ)))) := by
      have h1 : airyZero m = -|airyZero m| := by rw [abs_of_neg (airyZero_neg m)]; ring
      rw [h1, hv, ← hsm.2]; ring
    rw [hvm, abs_neg, abs_mul, abs_of_pos hκ] at hfar
    have ht : 2 * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ |x - chiTilde P.toCutoffParams c (m : ℝ)| * (5 * kappaComb * Bd) := by
      have h1 := mul_le_mul_of_nonneg_left hΔm hκ.le
      have e : kappaComb * (Bd / lam c * |x - chiTilde P.toCutoffParams c (m : ℝ)|) * lam c =
          kappaComb * Bd * |x - chiTilde P.toCutoffParams c (m : ℝ)| := by field_simp
      have h2 := mul_le_mul_of_nonneg_right (hfar.trans h1) hl0.le
      nlinarith only [h2, e]
    have h := nbr_alg (W := ‖Wtip P c d ((-v : ℝ) : ℂ)‖) (e := epsPrime P c m) (t := |x - chiTilde P.toCutoffParams c (m : ℝ)|)
      (tn := tn) (en := epsPrime P c n) (p := (n : ℝ) ^ (-(1 / 3) : ℝ)) (L := lam c)
      (σ := deriv (sigmaHat P.toCutoffParams c) x) (Kw := K1) (κ := kappaComb) (Bd := Bd) (Cn := Cn) (E := E)
      hK1 hκ hBd0 hCn hE hp0 hp1 hl0 hL1 (norm_nonneg _) hWL (abs_nonneg _) htn12 heEn he0m heEm ht hxm0 hdx.1 hdx.2
    exact h.trans (comb_final2 hKA hKB hKb1 hKb2 hX hY hZ)
  rcases hmn with h | h | h
  · -- central site
    subst h
    have heR : epsPrime P c m ≤ √E * (lam c * √(lam c)) := by
      have h1 : epsPrime P c m ≤ √(E * lam c ^ 3) := by
        have := Real.abs_le_sqrt heEn
        exact (le_abs_self _).trans this
      have h2 : √(E * lam c ^ 3) = √E * (lam c * √(lam c)) := by
        rw [Real.sqrt_mul hE, show lam c ^ 3 = lam c ^ 2 * lam c by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl0.le]
      rwa [h2] at h1
    have h := self_alg (W := ‖Wtip P c d ((-v : ℝ) : ℂ)‖) (e := epsPrime P c m) (t := tn) (p := (m : ℝ) ^ (-(1 / 3) : ℝ))
      (L := lam c) (R := lam c * √(lam c)) (σ := deriv (sigmaHat P.toCutoffParams c) x) (Kw := K1) (κ := kappaComb) (Bd := Bd)
      (Cn := Cn) (E := E) hK1 hκ hBd0.le hCn hE hp0 hl0 (norm_nonneg _) hWL (abs_nonneg _) he0n htn12 hw he8n heEn heR hR hdx.1 hdx.2
    exact h.trans (comb_final1 hKA hKB hKb1 hKb2 hX hY hZ)
  · exact hnb (Or.inr h)
  · exact hnb (Or.inl h)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.near_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms near_pt

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem near_ptOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce Cs Cn : ℝ) (hCs : 0 ≤ Cs) (hCn : 0 ≤ Cn) :
    ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      ∀ d : ℝ, |d| ≤ 1 / 100 → ∀ n : ℕ, 2 ≤ n → n ≤ Nsplit P.toCutoffParams c →
      ∀ x : ℝ, xiStar ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
      AiryCell n (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) →
      (∀ k : ℕ, 1 ≤ k → -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ≠ airyZero k) →
      ∀ m : ℕ, 2 ≤ m → m ≤ Nsplit P.toCutoffParams c → (m = n ∨ m + 1 = n ∨ m = n + 1) →
        x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ) →
        ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ *
          (Cn * nearN (epsPrimeOf D P c m) (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ))) *
          deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x ≤
        K * (lam c * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + lam c * √(lam c) * (n : ℝ) ^ (-(1 / 3) : ℝ) + lam c ^ 2) := by
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := hν
  have hκ := kappaComb_pos
  obtain ⟨K1, c1w, hK1, hc1w, hW⟩ := wtip_cell_boundOf D P hν Ce Cs hCs
  obtain ⟨Bd, c1b, hBd1, hc1b, hbil⟩ := sigmaHat_bilipOf D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  obtain ⟨c1u, hc1u, hU⟩ := uSiteOf_eq_chart D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨c1l, hc1l, hlam⟩ := lam_le_of_large (ε := kappaComb / 24) (by positivity)
  have hBd0 : 0 < Bd := by linarith
  have hKA : 0 ≤ 24 * K1 * kappaComb * Bd ^ 3 * Cn * E := by positivity
  have hKB : 0 ≤ 2 * K1 * kappaComb ^ 2 * Bd ^ 3 * Cn * E * √E := by positivity
  have hKb1 : 0 ≤ K1 * Bd ^ 3 * Cn * (144 * E + 144 * (5 * kappaComb * Bd * E / 2)) := by positivity
  have hKb2 : 0 ≤ K1 * Bd ^ 3 * Cn * (kappaComb ^ 2 * E ^ 2 + kappaComb ^ 2 * E * (5 * kappaComb * Bd * E / 2)) := by positivity
  refine ⟨24 * K1 * kappaComb * Bd ^ 3 * Cn * E + 2 * K1 * kappaComb ^ 2 * Bd ^ 3 * Cn * E * √E +
      K1 * Bd ^ 3 * Cn * (144 * E + 144 * (5 * kappaComb * Bd * E / 2)) +
      K1 * Bd ^ 3 * Cn * (kappaComb ^ 2 * E ^ 2 + kappaComb ^ 2 * E * (5 * kappaComb * Bd * E / 2)),
    max (max (max c1w c1b) (max c1s c1u)) (max c1l 1), by positivity, le_max_of_le_right (le_max_right _ _), ?_⟩
  intro c hc hH hdisp d hd n hn hnN x hx1 hx2 hcell hne m hm2 hmN hmn hxm
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcw, hcb⟩, hcs, hcu⟩, hcl, hc1⟩ := hc
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := lam_pos7 hc0
  have hLk : lam c ≤ kappaComb / 24 := hlam c hcl
  obtain ⟨hL1, hdata⟩ := hsd c hcs hH.1 hH.2.1 hH.2.2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp0 : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hp1 : (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hXs : xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ xiStar + 1 := (hdata (Nsplit P.toCutoffParams c) (by omega) (by omega)).1.2
  have hxI : x ∈ Icc xiStar (xiStar + 1) := ⟨hx1, hx2.trans hXs⟩
  have hsite : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 1) ∧
      kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) = |airyZero k| := by
    intro k hk hkN
    refine ⟨(hdata k hk (by omega)).1, ?_⟩
    have h1 := hU c hcu k hk (by omega)
    have h2 : UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k = airyZero k := by unfold UpperE8.uSiteOf; exact if_pos hkN
    rw [h2] at h1
    rw [abs_of_neg (airyZero_neg k)]; linarith
  obtain ⟨hbl, hder⟩ := hbil c hcb
  have hdsig : ∀ t ∈ Icc xiStar (xiStar + 1), 0 ≤ deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) t ∧
      deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) t * lam c ≤ Bd := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hder t ht
    have hd := h1.deriv
    rw [hd]
    refine ⟨by
      have : 0 < 1 / (4 * lam c) := by positivity
      linarith, ?_⟩
    rw [div_mul_cancel₀ _ hl0.ne']
    have := (div_le_div_iff_of_pos_right hl0).1 h3
    exact this
  have hdx := hdsig x hxI
  have hsn := hsite n hn hnN
  -- data at the central site
  obtain ⟨-, -, he0n, he8n, heEn, -⟩ := hdata n hn (by omega)
  set ds := deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ)) with hds
  have hdsn := hdsig _ hsn.1
  have heU : UpperE8.epsUOf D P c n = kappaComb * (ds * epsPrimeOf D P c n) := by
    unfold UpperE8.epsUOf; rw [if_pos ⟨hn, by omega⟩]
  set v := kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x with hv
  set tn := |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ)| with htn
  have hΔ := hbl x hxI _ hsn.1
  have hvn : v - |airyZero n| = kappaComb * (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ))) := by
    rw [hv, ← hsn.2]; ring
  have hcn := airy_cell_near hn hcell
  have htn12 : tn ≤ 12 * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb := by
    have h1 := hΔ.1
    have h2 : |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ))| ≤
        3 * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb := by
      rw [le_div_iff₀ hκ]
      have : |v - (|airyZero n|)| = kappaComb * |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ))| := by
        rw [hvn, abs_mul, abs_of_pos hκ]
      nlinarith only [this, hcn]
    rw [le_div_iff₀ hκ] at h2 ⊢
    nlinarith only [mul_le_mul_of_nonneg_right h1 hκ.le, mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 4 * lam c)]
  -- W bound
  have hWb := hW c hcw hH hdisp d hd n hn hnN v hcell hne
  have hWL : ‖UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)‖ * lam c ^ 2 ≤
      K1 * kappaComb ^ 2 * Bd ^ 2 * (n : ℝ) ^ (-(1 / 3) : ℝ) * (tn ^ 2 + epsPrimeOf D P c n ^ 2) := by
    have hA : (v - |airyZero n|) ^ 2 * lam c ^ 2 ≤ kappaComb ^ 2 * Bd ^ 2 * tn ^ 2 := by
      have h1 : |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ))| * lam c ≤ Bd * tn := by
        have := hΔ.2
        have h2 := mul_le_mul_of_nonneg_right hΔ.2 hl0.le
        have e : Bd / lam c * tn * lam c = Bd * tn := by field_simp
        linarith [h2, e]
      have h3 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, sq_abs] at h3
      rw [hvn]
      nlinarith only [h3, hκ]
    have hB : UpperE8.epsUOf D P c n ^ 2 * lam c ^ 2 ≤ kappaComb ^ 2 * Bd ^ 2 * epsPrimeOf D P c n ^ 2 := by
      rw [heU]
      have h1 : ds * lam c * epsPrimeOf D P c n ≤ Bd * epsPrimeOf D P c n := mul_le_mul_of_nonneg_right hdsn.2 he0n.le
      have h2 := pow_le_pow_left₀ (by have := hdsn.1; positivity) h1 2
      have e : (kappaComb * (ds * epsPrimeOf D P c n)) ^ 2 * lam c ^ 2 = kappaComb ^ 2 * (ds * lam c * epsPrimeOf D P c n) ^ 2 := by ring
      rw [e]
      nlinarith only [h2, hκ]
    have hp := (n : ℝ) ^ (-(1 / 3) : ℝ)
    calc ‖UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)‖ * lam c ^ 2 ≤
          K1 * (n : ℝ) ^ (-(1 / 3) : ℝ) * ((v - |airyZero n|) ^ 2 + UpperE8.epsUOf D P c n ^ 2) * lam c ^ 2 :=
          mul_le_mul_of_nonneg_right hWb (by positivity)
      _ = K1 * (n : ℝ) ^ (-(1 / 3) : ℝ) * ((v - |airyZero n|) ^ 2 * lam c ^ 2 + UpperE8.epsUOf D P c n ^ 2 * lam c ^ 2) := by ring
      _ ≤ K1 * (n : ℝ) ^ (-(1 / 3) : ℝ) * (kappaComb ^ 2 * Bd ^ 2 * tn ^ 2 + kappaComb ^ 2 * Bd ^ 2 * epsPrimeOf D P c n ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
      _ = _ := by ring
  have hw : 12 * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb ≤ 1 / 2 := by
    rw [div_le_iff₀ hκ]
    nlinarith only [hLk, hp0, hp1, hl0, hκ, mul_le_mul_of_nonneg_left hp1 hl0.le]
  have hR : 0 ≤ lam c * √(lam c) := by positivity
  have hX : 0 ≤ lam c * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 := by positivity
  have hY : 0 ≤ lam c * √(lam c) * (n : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
  have hZ : 0 ≤ lam c ^ 2 := by positivity
  have hnb : (m = n + 1 ∨ m + 1 = n) →
      ‖UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)‖ * (Cn * nearN (epsPrimeOf D P c m) (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ))) *
        deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x ≤
      (24 * K1 * kappaComb * Bd ^ 3 * Cn * E + 2 * K1 * kappaComb ^ 2 * Bd ^ 3 * Cn * E * √E +
      K1 * Bd ^ 3 * Cn * (144 * E + 144 * (5 * kappaComb * Bd * E / 2)) +
      K1 * Bd ^ 3 * Cn * (kappaComb ^ 2 * E ^ 2 + kappaComb ^ 2 * E * (5 * kappaComb * Bd * E / 2))) *
        (lam c * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + lam c * √(lam c) * (n : ℝ) ^ (-(1 / 3) : ℝ) + lam c ^ 2) := by
    intro hmn'
    have hxm0 : 0 < |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ)| := abs_pos.2 (sub_ne_zero.2 hxm)
    obtain ⟨-, -, he0m, he8m, heEm, -⟩ := hdata m hm2 (by omega)
    have hsm := hsite m hm2 hmN
    have hfar := airy_cell_far hn hcell (k := m) (by omega) hmn'
    have hΔm := (hbl x hxI _ hsm.1).2
    have hvm : -v - airyZero m = -(kappaComb * (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ)))) := by
      have h1 : airyZero m = -|airyZero m| := by rw [abs_of_neg (airyZero_neg m)]; ring
      rw [h1, hv, ← hsm.2]; ring
    rw [hvm, abs_neg, abs_mul, abs_of_pos hκ] at hfar
    have ht : 2 * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ)| * (5 * kappaComb * Bd) := by
      have h1 := mul_le_mul_of_nonneg_left hΔm hκ.le
      have e : kappaComb * (Bd / lam c * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ)|) * lam c =
          kappaComb * Bd * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ)| := by field_simp
      have h2 := mul_le_mul_of_nonneg_right (hfar.trans h1) hl0.le
      nlinarith only [h2, e]
    have h := nbr_alg (W := ‖UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)‖) (e := epsPrimeOf D P c m) (t := |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ)|)
      (tn := tn) (en := epsPrimeOf D P c n) (p := (n : ℝ) ^ (-(1 / 3) : ℝ)) (L := lam c)
      (σ := deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) (Kw := K1) (κ := kappaComb) (Bd := Bd) (Cn := Cn) (E := E)
      hK1 hκ hBd0 hCn hE hp0 hp1 hl0 hL1 (norm_nonneg _) hWL (abs_nonneg _) htn12 heEn he0m heEm ht hxm0 hdx.1 hdx.2
    exact h.trans (comb_final2 hKA hKB hKb1 hKb2 hX hY hZ)
  rcases hmn with h | h | h
  · -- central site
    subst h
    have heR : epsPrimeOf D P c m ≤ √E * (lam c * √(lam c)) := by
      have h1 : epsPrimeOf D P c m ≤ √(E * lam c ^ 3) := by
        have := Real.abs_le_sqrt heEn
        exact (le_abs_self _).trans this
      have h2 : √(E * lam c ^ 3) = √E * (lam c * √(lam c)) := by
        rw [Real.sqrt_mul hE, show lam c ^ 3 = lam c ^ 2 * lam c by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl0.le]
      rwa [h2] at h1
    have h := self_alg (W := ‖UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)‖) (e := epsPrimeOf D P c m) (t := tn) (p := (m : ℝ) ^ (-(1 / 3) : ℝ))
      (L := lam c) (R := lam c * √(lam c)) (σ := deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) (Kw := K1) (κ := kappaComb) (Bd := Bd)
      (Cn := Cn) (E := E) hK1 hκ hBd0.le hCn hE hp0 hl0 (norm_nonneg _) hWL (abs_nonneg _) he0n htn12 hw he8n heEn heR hR hdx.1 hdx.2
    exact h.trans (comb_final1 hKA hKB hKb1 hKb2 hX hY hZ)
  · exact hnb (Or.inr h)
  · exact hnb (Or.inl h)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.near_ptOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms near_ptOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
