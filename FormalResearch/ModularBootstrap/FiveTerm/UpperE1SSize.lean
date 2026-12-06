module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1SJet
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma

/-!
# FIVE-U package E1, the size of the jet of `S` (Lemma C11 (1), taper derivative clauses)

`G0_bound`: `|λ s_Ai - τ̂(χ^sh_a)| a ≤ C ε`; `S_sizes`: `a S_1 ≍ ε`, `|S_2| a ≤ C S_1`, `|S_3| a² ≤ C S_1`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

lemma thS1_le_N : ∃ B : ℝ, 0 < B ∧ ∀ N : ℝ, 0 < N → ∀ a : ℝ, |thS1 N a| ≤ B / N := by
  obtain ⟨B, hB, -, -, hb⟩ := thetaCut_jet
  refine ⟨B, hB, fun N hN a => ?_⟩
  unfold thS1
  rw [abs_div, abs_of_pos hN]
  exact div_le_div_of_nonneg_right (hb _).1 hN.le

lemma tauHat_eq_lam_mul (P : CutoffParams) {c : ℝ} (hc : 0 < c) (x : ℝ) : tauHat P c x = lam c * sigmaHat P c x := by
  have hl : lam c ≠ 0 := by unfold lam lambdaComb; have := kTip_pos; positivity
  unfold sigmaHat
  field_simp

lemma tauHatOf_eq_lam_mul (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    tauHatOf D P c x = lam c * sigmaHatOf D P c x := by
  have hl : lam c ≠ 0 := by unfold lam lambdaComb; have := kTip_pos; positivity
  unfold sigmaHatOf
  field_simp

lemma mul_rpow_le_eps {_c a : ℝ} (ha : 1 ≤ a) {p : ℝ} (hp : 1 + p ≤ 2 / 3) :
    a * a ^ p ≤ a ^ (2 / 3 : ℝ) := by
  have ha0 : 0 < a := by linarith
  have h1 : a * a ^ p = a ^ (1 + p) := by
    rw [Real.rpow_add ha0, Real.rpow_one]
  rw [h1]
  exact Real.rpow_le_rpow_of_exponent_le ha hp

/-- `|λ s_Ai(a) - τ̂(χ^sh_a)| a ≤ (50000 + C_s) ε`. -/
lemma G0Of_bound (D : OuterTipDatum) (P : CutoffParams) : ∃ C0 : ℝ, 0 < C0 ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
    |GfunOf D P c a| * a ≤ C0 * epsA c a := by
  obtain ⟨Cs, hCs, c1s, hc1s, hs⟩ := sigmaHatOf_site_error D P
  refine ⟨50000 + Cs, by positivity, c1s, hc1s, fun c hc a ha => ?_⟩
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have hl : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  obtain ⟨-, hs2⟩ := hs c hc a ha
  obtain ⟨h1, -⟩ := airySite_close ha
  have e : GfunOf D P c a = lam c * (airySite a - sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a)) := by
    unfold GfunOf RfunOf
    rw [tauHatOf_eq_lam_mul D P hc0]; ring
  have hd : |airySite a - sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a)| ≤
      50000 * a ^ (-(4 / 3) : ℝ) + Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) := by
    have : airySite a - sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a) =
        (airySite a - airySitePhi a) - (sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a) - airySitePhi a) := by ring
    rw [this]
    exact (abs_sub _ _).trans (add_le_add h1 hs2)
  have hc23 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hc23' : 0 ≤ c ^ (-(2 / 3) : ℝ) := (Real.rpow_pos_of_pos hc0 _).le
  have hp1 : 0 ≤ a ^ (-(4 / 3) : ℝ) := (Real.rpow_pos_of_pos ha0 _).le
  have hp2 : 0 ≤ a ^ (-(2 / 3) : ℝ) := (Real.rpow_pos_of_pos ha0 _).le
  have m1 := mul_rpow_le_eps (_c := c) ha (p := -(4 / 3)) (by norm_num)
  have m2 := mul_rpow_le_eps (_c := c) ha (p := -(2 / 3)) (by norm_num)
  have hE : 0 < a ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ha0 _
  rw [e, abs_mul, abs_of_pos hl]
  have h3 : |airySite a - sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a)| * a ≤ (50000 + Cs) * a ^ (2 / 3 : ℝ) := by
    have h4 := mul_le_mul_of_nonneg_right hd ha0.le
    have h5 : (50000 * a ^ (-(4 / 3) : ℝ) + Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) * a =
        50000 * (a * a ^ (-(4 / 3) : ℝ)) + Cs * c ^ (-(2 / 3) : ℝ) * (a * a ^ (-(2 / 3) : ℝ)) := by ring
    rw [h5] at h4
    have h6 : Cs * c ^ (-(2 / 3) : ℝ) * (a * a ^ (-(2 / 3) : ℝ)) ≤ Cs * a ^ (2 / 3 : ℝ) := by
      calc Cs * c ^ (-(2 / 3) : ℝ) * (a * a ^ (-(2 / 3) : ℝ)) ≤ Cs * 1 * a ^ (2 / 3 : ℝ) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hc23 hCs.le) m2 (by positivity) (by positivity)
        _ = _ := by ring
    nlinarith only [h4, h6, m1]
  calc lam c * |airySite a - sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a)| * a
      = lam c * (|airySite a - sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a)| * a) := by ring
    _ ≤ lam c * ((50000 + Cs) * a ^ (2 / 3 : ℝ)) := mul_le_mul_of_nonneg_left h3 hl.le
    _ = (50000 + Cs) * epsA c a := by unfold epsA; ring

lemma G0_bound (P : CutoffParams) : ∃ C0 : ℝ, 0 < C0 ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
    |Gfun P c a| * a ≤ C0 * epsA c a := by
  obtain ⟨C0, hC0, c1, hc1, h⟩ := G0Of_bound virasoroOuterTipDatum P
  refine ⟨C0, hC0, max c1 1, hc1.trans (le_max_left _ _), fun c hc a ha => ?_⟩
  have hc0 : 0 < c := by have := (le_max_right c1 1).trans hc; linarith
  rw [← GfunOf_virasoro P hc0 (by linarith)]
  exact h c ((le_max_left _ _).trans hc) a ha

lemma t_aux {c ε r K : ℝ} (hc : 0 < c) (hε : 0 < ε) (hK : 1 ≤ K) (hr : K⁻¹ * ε ≤ r) (hcε : 1 ≤ c * ε) :
    c⁻¹ * (r ^ 2)⁻¹ * ε ≤ K ^ 2 ∧ c⁻¹ * (r ^ 3)⁻¹ * ε ^ 2 ≤ K ^ 3 := by
  have hK0 : 0 < K := by linarith
  have hr0 : 0 < K⁻¹ * ε := by positivity
  have hrr : 0 < r := lt_of_lt_of_le hr0 hr
  have hce : 0 < c * ε := by positivity
  constructor
  · have h1 : (r ^ 2)⁻¹ ≤ ((K⁻¹ * ε) ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hr0.le hr 2)
    have h2 : c⁻¹ * (r ^ 2)⁻¹ * ε ≤ c⁻¹ * ((K⁻¹ * ε) ^ 2)⁻¹ * ε := by gcongr
    have h3 : c⁻¹ * ((K⁻¹ * ε) ^ 2)⁻¹ * ε = K ^ 2 * (c * ε)⁻¹ := by field_simp
    have h4 : (c * ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcε
    calc c⁻¹ * (r ^ 2)⁻¹ * ε ≤ K ^ 2 * (c * ε)⁻¹ := h2.trans h3.le
      _ ≤ K ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = K ^ 2 := mul_one _
  · have h1 : (r ^ 3)⁻¹ ≤ ((K⁻¹ * ε) ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hr0.le hr 3)
    have h2 : c⁻¹ * (r ^ 3)⁻¹ * ε ^ 2 ≤ c⁻¹ * ((K⁻¹ * ε) ^ 3)⁻¹ * ε ^ 2 := by gcongr
    have h3 : c⁻¹ * ((K⁻¹ * ε) ^ 3)⁻¹ * ε ^ 2 = K ^ 3 * (c * ε)⁻¹ := by field_simp
    have h4 : (c * ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcε
    calc c⁻¹ * (r ^ 3)⁻¹ * ε ^ 2 ≤ K ^ 3 * (c * ε)⁻¹ := h2.trans h3.le
      _ ≤ K ^ 3 * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = K ^ 3 := mul_one _


/-- **Sizes of the jet of `S`** over `D : OuterTipDatum`: for `1 ≤ a ≤ k_tip c/4`, `c` large and `t1, t2, t3` satisfying the `τ̂`-jet bounds,
`S_1 > 0`, `ε ≤ L a S_1`, `a S_1 ≤ C ε`, `|S_2| a ≤ C S_1`, `|S_3| a² ≤ C S_1`.  Class: proved. -/
theorem S_sizesOf (D : OuterTipDatum) (P : CutoffParams) {B Kw : ℝ} (hB : 1 ≤ B) (hKw : 1 ≤ Kw) :
    ∃ L Cc : ℝ, 1 ≤ L ∧ 0 < Cc ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ t1 t2 t3 : ℝ → ℝ,
      (∀ x : ℝ, xiStar + Kw / c < x → x ≤ xiStar + 1 →
        1 / 2 ≤ t1 x ∧ |t1 x| ≤ B ∧ |t2 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 2)⁻¹) ∧
          |t3 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 3)⁻¹)) →
      ∀ a : ℝ, 1 ≤ a → a ≤ kTip / 4 * c →
        0 < sj1Of D P c t1 a ∧ epsA c a ≤ L * (a * sj1Of D P c t1 a) ∧ a * sj1Of D P c t1 a ≤ Cc * epsA c a ∧
          |sj2Of D P c t1 t2 a| * a ≤ Cc * sj1Of D P c t1 a ∧ |sj3Of D P c t1 t2 t3 a| * a ^ 2 ≤ Cc * sj1Of D P c t1 a := by
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  obtain ⟨C0, hC0, c1g, hc1g, hG⟩ := G0Of_bound D P
  obtain ⟨Bθ, hBθ, hth⟩ := thetaScale_jet
  obtain ⟨B1, hB1, hth1⟩ := thS1_le_N
  obtain ⟨cL, hcL, hL⟩ := lam_mul_large ((Kw + 1) * K)
  have hν := P.ν0_pos
  have hK0 : 0 < K := by linarith
  set Bt : ℝ := B * (1 + K ^ 3) with hBt
  have hBt0 : 0 ≤ Bt := by positivity
  set Z : ℝ := 8 * (Bt + B + 1) * K ^ 2 with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set L : ℝ := max (2 * K) 8 with hLdef
  have hL1 : 1 ≤ L := le_trans (by norm_num) (le_max_right _ _)
  have hL2K : 2 * K ≤ L := le_max_left _ _
  have hL8 : 8 ≤ L := le_max_right _ _
  set CA : ℝ := 400000 with hCA
  set K2 : ℝ := Z ^ 2 + CA ^ 2 + Bθ * C0 + 2 * Bθ * (CA + Z) with hK2
  set K3 : ℝ := Z ^ 2 + CA ^ 2 + Bθ * C0 + 3 * Bθ * (CA + Z) + 3 * Bθ * (CA ^ 2 + Z ^ 2) with hK3
  have hK20 : 0 ≤ K2 := by positivity
  have hK30 : 0 ≤ K3 := by positivity
  set Cc : ℝ := (max Z CA + 1) + 2 * L * K2 + 2 * L * K3 with hCc
  have hmax0 : 0 ≤ max Z CA := le_trans hZ0 (le_max_left _ _)
  have hCc0 : 0 < Cc := by positivity
  refine ⟨2 * L, Cc, by linarith, hCc0,
    max (max (max c1x c1g) (max cL (2 / P.ν0))) (4 * L * C0 * B1 / P.ν0 + 1), ?_, fun c hc t1 t2 t3 htb a ha hac => ?_⟩
  · refine le_trans hc1x ?_
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcx, hcg⟩, hcL', hc2⟩, hc3⟩ := hc
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hlt, hrlo, hrε, hr1, hrc, hx1, hx1lo, hx1hi, hx2, hx3⟩ := hsz c hcx a ha hac
  set x := chiShOf D.toOuterStripDatum P c a with hxdef
  set r := x - xiStar with hr
  set ε := epsA c a with hεdef
  have hε0 : 0 < ε := epsA_pos hc0 ha0
  have hε1 : ε ≤ 2 / 5 := epsA_le hc0 ha0 hac
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hcl : (Kw + 1) * K ≤ c * lam c := hL c hcL'
  have hKcε : (Kw + 1) * K ≤ c * ε := by
    have h1 : 1 ≤ a ^ (2 / 3 : ℝ) := Real.one_le_rpow ha (by norm_num)
    have h2 : c * lam c ≤ c * ε := by
      unfold epsA at hεdef
      rw [hεdef]
      nlinarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg hc0.le hlam0.le)]
    linarith only [hcl, h2]
  have hcε : 1 ≤ c * ε := by nlinarith only [hKcε, hK, hKw]
  have hKwc : Kw / c < K⁻¹ * ε := by
    rw [inv_mul_eq_div, div_lt_div_iff₀ hc0 hK0]
    nlinarith only [hKcε, hK0]
  have hKwr : xiStar + Kw / c < x := by linarith only [hrlo, hKwc, hr]
  obtain ⟨ht1lo, ht1hi, ht2, ht3⟩ := htb x hKwr (by linarith only [hr1, hr])
  obtain ⟨ta1, ta2⟩ := t_aux hc0 hε0 hK hrlo hcε
  have hK23 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
  have ht2' : |t2 x| * ε ≤ Bt := by
    have h1 := mul_le_mul_of_nonneg_right ht2 hε0.le
    have e : B * (1 + c⁻¹ * (r ^ 2)⁻¹) * ε = B * ε + B * (c⁻¹ * (r ^ 2)⁻¹ * ε) := by ring
    rw [hr] at e
    have h2 : B * (c⁻¹ * ((x - xiStar) ^ 2)⁻¹ * ε) ≤ B * K ^ 2 := mul_le_mul_of_nonneg_left ta1 (by linarith)
    have h3 : B * ε ≤ B := by nlinarith only [hε1, hB]
    have h4 : B * K ^ 2 ≤ B * K ^ 3 := mul_le_mul_of_nonneg_left hK23 (by linarith)
    rw [hBt]
    nlinarith only [h1, e, h2, h3, h4]
  have ht3' : |t3 x| * ε ^ 2 ≤ Bt := by
    have h1 := mul_le_mul_of_nonneg_right ht3 (sq_nonneg ε)
    have e : B * (1 + c⁻¹ * (r ^ 3)⁻¹) * ε ^ 2 = B * ε ^ 2 + B * (c⁻¹ * (r ^ 3)⁻¹ * ε ^ 2) := by ring
    rw [hr] at e
    have h2 : B * (c⁻¹ * ((x - xiStar) ^ 3)⁻¹ * ε ^ 2) ≤ B * K ^ 3 := mul_le_mul_of_nonneg_left ta2 (by linarith)
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε1, hε0]
    have h3 : B * ε ^ 2 ≤ B := by nlinarith only [hε2, hB]
    rw [hBt]
    nlinarith only [h1, e, h2, h3]
  obtain ⟨R1lo, R1hi, R1nn, R2b, R3b⟩ := alg_R ha hε0 hK hB hBt0 hx1 hx1lo hx1hi hx2 hx3 ht1lo
    ((le_abs_self _).trans ht1hi) ht2' ht3'
  obtain ⟨A1lo, A1hi, A1nn, A2b, A3b⟩ := airyA_bounds hc0 ha
  have hNge := (nsplit_ge P ((by linarith : 2 / P.ν0 ≤ c))).2
  have hNpos : 0 < (Nsplit P c : ℝ) := by
    have := (nsplit_ge P ((by linarith : 2 / P.ν0 ≤ c))).1
    linarith
  obtain ⟨hch, hmem, hbd, -, -⟩ := hth (Nsplit P c : ℝ) hNpos
  obtain ⟨b1, b2, b3⟩ := hbd a ha0
  have hθ1 : |thS1 (Nsplit P c : ℝ) a| * a ≤ Bθ := by rwa [le_div_iff₀ ha0] at b1
  have hθ2 : |thS2 (Nsplit P c : ℝ) a| * a ^ 2 ≤ Bθ := by rwa [le_div_iff₀ (by positivity)] at b2
  have hθ3 : |thS3 (Nsplit P c : ℝ) a| * a ^ 3 ≤ Bθ := by rwa [le_div_iff₀ (by positivity)] at b3
  obtain ⟨hθ0, hθ0'⟩ := hmem a
  have hθ1s : 2 * L * C0 * |thS1 (Nsplit P c : ℝ) a| ≤ 1 := by
    have h1 := hth1 (Nsplit P c : ℝ) hNpos a
    have h2 : 2 * L * C0 * B1 ≤ (Nsplit P c : ℝ) := by
      have : 4 * L * C0 * B1 / P.ν0 ≤ c := by linarith only [hc3]
      rw [div_le_iff₀ hν] at this
      nlinarith only [this, hNge]
    calc 2 * L * C0 * |thS1 (Nsplit P c : ℝ) a| ≤ 2 * L * C0 * (B1 / (Nsplit P c : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * L * C0 * B1) / (Nsplit P c : ℝ) := by ring
      _ ≤ 1 := by rw [div_le_one hNpos]; exact h2
  have hG0 := hG c hcg a ha
  -- the data in the form of the algebra lemmas
  have hR1lo' : ε ≤ L * (a * (t1 x * xj1Of D.toOuterStripDatum P c a)) := by
    have : ε ≤ 2 * K * (a * (t1 x * xj1Of D.toOuterStripDatum P c a)) := R1lo
    have h2 : 2 * K * (a * (t1 x * xj1Of D.toOuterStripDatum P c a)) ≤ L * (a * (t1 x * xj1Of D.toOuterStripDatum P c a)) :=
      mul_le_mul_of_nonneg_right hL2K (by positivity)
    linarith only [this, h2]
  have hA1lo' : ε ≤ L * (a * (lam c * airySite1 a)) := by
    have h2 : 8 * (a * (lam c * airySite1 a)) ≤ L * (a * (lam c * airySite1 a)) :=
      mul_le_mul_of_nonneg_right hL8 (by positivity)
    linarith only [A1lo, h2]
  have hA1hi' : a * (lam c * airySite1 a) ≤ CA * ε := by
    rw [hCA]; linarith only [A1hi, hε0]
  have hA2' : |lam c * airySite2 a| * a ≤ CA * (lam c * airySite1 a) := A2b
  have hA3' : |lam c * airySite3 a| * a ^ 2 ≤ CA * (lam c * airySite1 a) := A3b
  have h1' := alg_S_one (θ0 := thS (Nsplit P c : ℝ) a) (θ1 := thS1 (Nsplit P c : ℝ) a)
    (G0 := GfunOf D P c a) (C0 := C0) (CR := Z) (CA := CA) ha hε0 hL1 hC0.le hθ0 hθ0' hθ1s hG0 hR1lo' R1hi hA1lo' hA1hi'
  have e1 : sj1Of D P c t1 a = (t1 x * xj1Of D.toOuterStripDatum P c a) + thS1 (Nsplit P c : ℝ) a * GfunOf D P c a +
      thS (Nsplit P c : ℝ) a * (lam c * airySite1 a - t1 x * xj1Of D.toOuterStripDatum P c a) := by
    unfold sj1Of rj1Of; ring
  obtain ⟨hS1lo, hS1hi⟩ := h1'
  rw [← e1] at hS1lo hS1hi
  have hS1pos : 0 < sj1Of D P c t1 a := by
    by_contra hcon
    push Not at hcon
    have : 2 * L * (a * sj1Of D P c t1 a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos ha0.le hcon)
    linarith only [hS1lo, this, hε0]
  have hS1c : a * sj1Of D P c t1 a ≤ Cc * ε := by
    refine hS1hi.trans (mul_le_mul_of_nonneg_right ?_ hε0.le)
    rw [hCc]
    have : 0 ≤ 2 * L * K2 := by positivity
    have : 0 ≤ 2 * L * K3 := by positivity
    linarith only [this, ‹0 ≤ 2 * L * K2›]
  -- second derivative
  have h2' := alg_S_two (θ0 := thS (Nsplit P c : ℝ) a) (θ1 := thS1 (Nsplit P c : ℝ) a)
    (θ2 := thS2 (Nsplit P c : ℝ) a) (R1 := t1 x * xj1Of D.toOuterStripDatum P c a) (A1 := lam c * airySite1 a)
    (R2 := t2 x * xj1Of D.toOuterStripDatum P c a ^ 2 + t1 x * xj2Of D.toOuterStripDatum P c a) (A2 := lam c * airySite2 a) (G0 := GfunOf D P c a)
    (Bθ := Bθ) (C0 := C0) (CR := Z) (CA := CA) ha hε0 hBθ.le hC0.le hZ0 (by positivity) hθ0 hθ0' hθ1 hθ2 hG0 R1nn A1nn
    R1hi hA1hi' R2b hA2'
  have e2 : sj2Of D P c t1 t2 a = (t2 x * xj1Of D.toOuterStripDatum P c a ^ 2 + t1 x * xj2Of D.toOuterStripDatum P c a) + thS2 (Nsplit P c : ℝ) a * GfunOf D P c a +
      2 * (thS1 (Nsplit P c : ℝ) a * (lam c * airySite1 a - t1 x * xj1Of D.toOuterStripDatum P c a)) +
      thS (Nsplit P c : ℝ) a * (lam c * airySite2 a - (t2 x * xj1Of D.toOuterStripDatum P c a ^ 2 + t1 x * xj2Of D.toOuterStripDatum P c a)) := by
    unfold sj2Of rj2Of rj1Of; ring
  rw [← e2] at h2'
  have h3' := alg_S_three (θ0 := thS (Nsplit P c : ℝ) a) (θ1 := thS1 (Nsplit P c : ℝ) a)
    (θ2 := thS2 (Nsplit P c : ℝ) a) (θ3 := thS3 (Nsplit P c : ℝ) a) (R1 := t1 x * xj1Of D.toOuterStripDatum P c a)
    (A1 := lam c * airySite1 a) (R2 := t2 x * xj1Of D.toOuterStripDatum P c a ^ 2 + t1 x * xj2Of D.toOuterStripDatum P c a) (A2 := lam c * airySite2 a)
    (R3 := t3 x * xj1Of D.toOuterStripDatum P c a ^ 3 + 3 * (t2 x * (xj1Of D.toOuterStripDatum P c a * xj2Of D.toOuterStripDatum P c a)) + t1 x * xj3Of D.toOuterStripDatum P c a)
    (A3 := lam c * airySite3 a) (G0 := GfunOf D P c a) (Bθ := Bθ) (C0 := C0) (CR := Z) (CA := CA)
    ha hε0 hBθ.le hC0.le hZ0 (by positivity) hθ0 hθ0' hθ1 hθ2 hθ3 hG0 R1nn A1nn R1hi hA1hi' R2b hA2' R3b hA3'
  have e3 : sj3Of D P c t1 t2 t3 a = (t3 x * xj1Of D.toOuterStripDatum P c a ^ 3 + 3 * (t2 x * (xj1Of D.toOuterStripDatum P c a * xj2Of D.toOuterStripDatum P c a)) + t1 x * xj3Of D.toOuterStripDatum P c a) +
      thS3 (Nsplit P c : ℝ) a * GfunOf D P c a +
      3 * (thS2 (Nsplit P c : ℝ) a * (lam c * airySite1 a - t1 x * xj1Of D.toOuterStripDatum P c a)) +
      3 * (thS1 (Nsplit P c : ℝ) a * (lam c * airySite2 a - (t2 x * xj1Of D.toOuterStripDatum P c a ^ 2 + t1 x * xj2Of D.toOuterStripDatum P c a))) +
      thS (Nsplit P c : ℝ) a * (lam c * airySite3 a -
        (t3 x * xj1Of D.toOuterStripDatum P c a ^ 3 + 3 * (t2 x * (xj1Of D.toOuterStripDatum P c a * xj2Of D.toOuterStripDatum P c a)) + t1 x * xj3Of D.toOuterStripDatum P c a)) := by
    unfold sj3Of rj3Of rj2Of rj1Of; ring
  rw [← e3] at h3'
  have hεS : ε ≤ 2 * L * (a * sj1Of D P c t1 a) := hS1lo
  have hLK2 : 2 * L * K2 ≤ Cc := by
    rw [hCc]
    have : 0 ≤ 2 * L * K3 := by positivity
    linarith only [this, hmax0]
  have hLK3 : 2 * L * K3 ≤ Cc := by
    rw [hCc]
    have : 0 ≤ 2 * L * K2 := by positivity
    linarith only [this, hmax0]
  refine ⟨hS1pos, hS1lo, hS1c, ?_, ?_⟩
  · have h4 : |sj2Of D P c t1 t2 a| * a * a ≤ (2 * L * K2 * sj1Of D P c t1 a) * a := by
      calc |sj2Of D P c t1 t2 a| * a * a = |sj2Of D P c t1 t2 a| * a ^ 2 := by ring
        _ ≤ K2 * ε := h2'
        _ ≤ K2 * (2 * L * (a * sj1Of D P c t1 a)) := mul_le_mul_of_nonneg_left hεS hK20
        _ = (2 * L * K2 * sj1Of D P c t1 a) * a := by ring
    have h5 := le_of_mul_le_mul_right h4 ha0
    exact h5.trans (mul_le_mul_of_nonneg_right hLK2 hS1pos.le)
  · have h4 : |sj3Of D P c t1 t2 t3 a| * a ^ 2 * a ≤ (2 * L * K3 * sj1Of D P c t1 a) * a := by
      calc |sj3Of D P c t1 t2 t3 a| * a ^ 2 * a = |sj3Of D P c t1 t2 t3 a| * a ^ 3 := by ring
        _ ≤ K3 * ε := h3'
        _ ≤ K3 * (2 * L * (a * sj1Of D P c t1 a)) := mul_le_mul_of_nonneg_left hεS hK30
        _ = (2 * L * K3 * sj1Of D P c t1 a) * a := by ring
    have h5 := le_of_mul_le_mul_right h4 ha0
    exact h5.trans (mul_le_mul_of_nonneg_right hLK3 hS1pos.le)

/-- **Sizes of the jet of `S`**, Virasoro instance of `S_sizesOf`. -/
theorem S_sizes (P : CutoffParams) {B Kw : ℝ} (hB : 1 ≤ B) (hKw : 1 ≤ Kw) :
    ∃ L Cc : ℝ, 1 ≤ L ∧ 0 < Cc ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ t1 t2 t3 : ℝ → ℝ,
      (∀ x : ℝ, xiStar + Kw / c < x → x ≤ xiStar + 1 →
        1 / 2 ≤ t1 x ∧ |t1 x| ≤ B ∧ |t2 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 2)⁻¹) ∧
          |t3 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 3)⁻¹)) →
      ∀ a : ℝ, 1 ≤ a → a ≤ kTip / 4 * c →
        0 < sj1 P c t1 a ∧ epsA c a ≤ L * (a * sj1 P c t1 a) ∧ a * sj1 P c t1 a ≤ Cc * epsA c a ∧
          |sj2 P c t1 t2 a| * a ≤ Cc * sj1 P c t1 a ∧ |sj3 P c t1 t2 t3 a| * a ^ 2 ≤ Cc * sj1 P c t1 a := by
  obtain ⟨L, Cc, hL, hCc, c1, hc1, h⟩ := S_sizesOf virasoroOuterTipDatum P hB hKw
  refine ⟨L, Cc, hL, hCc, max c1 1, hc1.trans (le_max_left _ _), fun c hc t1 t2 t3 htb a ha hac => ?_⟩
  have hc0 : 0 < c := by have := (le_max_right c1 1).trans hc; linarith
  have ha' : 1 / 2 ≤ a := by linarith
  rw [← sj1Of_virasoro P hc0 ha' t1, ← sj2Of_virasoro P hc0 ha' t1 t2, ← sj3Of_virasoro P hc0 ha' t1 t2 t3]
  exact h c ((le_max_left _ _).trans hc) t1 t2 t3 htb a ha hac

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.S_sizesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S_sizesOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.S_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S_sizes

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
