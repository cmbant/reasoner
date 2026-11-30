module

public import FormalResearch.ModularBootstrap.Mixtures.HBClustersSrc
public import FormalResearch.ModularBootstrap.Integrality.HBReserveMeasure
public import FormalResearch.ModularBootstrap.Integrality.IntMainAnalysis

/-!
# Every prescribed site carries mass at least one (`int:hb-integer`)

`integrality.tex`, Theorem INT-3HB (`int:hb-integer`): "each prescribed site has raw mass tending to
infinity exponentially by `dsl:hb-clusters`(a) and its prescribed-site conclusion".  The sequence
statement `gt_hb_clusters_prescribed_raw_src` is converted into a statement for the real charge `c`
and the sites `F.s c z` of an `HBSiteFamily`:

`hb_site_mass_ge_one`: for large `c`, every crossing measure carried by `X_c ∪ [B(c) - η, ∞)`,
`0 ≤ η ≤ 1`, has mass at least `1` at every prescribed site.

All statements are **proved**.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.TwoLevel
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Blowup
open FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.FoldTip
open FormalResearch.ModularBootstrap.Duality

/-- The exponentially large denominator of `dsl:hb-raw` is at least `2` for large `c`. -/
lemma exists_den_ge_two {A L2 : ℝ} (hA : 0 < A) (hL2 : 0 < L2) (Kd : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      2 ≤ A * c ^ (-(1 / 6 : ℝ)) * Real.exp (L2 * c - Kd * c ^ ((1 : ℝ) / 3)) := by
  set K0 : ℝ := |Kd| + 1 / 2 with hK0
  set R : ℝ := max 1 ((2 * K0 + 4 / A + 1) / L2 + 1) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  refine ⟨R ^ 3, by positivity, fun {c} hc => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  set r : ℝ := c ^ ((1 : ℝ) / 3) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hc0 _
  have hc3 : c = r ^ 3 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hrR : R ≤ r := by
    by_contra hlt
    push Not at hlt
    have : r ^ 3 < R ^ 3 := pow_lt_pow_left₀ hlt hr0.le (by norm_num)
    rw [← hc3] at this; linarith
  have hr1 : 1 ≤ r := hR1.trans hrR
  -- log bound
  have hlog : Real.log c ≤ 3 * r := by
    have := Real.log_le_rpow_div hc0.le (show (0 : ℝ) < 1 / 3 by norm_num)
    rw [← hr] at this
    linarith
  have hpow : c ^ (-(1 / 6 : ℝ)) ≥ Real.exp (-(r / 2)) := by
    rw [Real.rpow_def_of_pos hc0, ge_iff_le]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have hrL : (2 * K0 + 4 / A + 1) / L2 + 1 ≤ r := (le_max_right _ _).trans hrR
  have hr2 : (2 * K0 + 4 / A + 1) ≤ L2 * r ^ 2 := by
    have h1 : (2 * K0 + 4 / A + 1) / L2 ≤ r := by linarith
    rw [div_le_iff₀ hL2] at h1
    have h2 : L2 * r ≤ L2 * r ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hL2.le
    linarith
  have hX : 2 / A + 1 ≤ L2 * c - Kd * r - r / 2 := by
    have hK : Kd * r ≤ |Kd| * r := mul_le_mul_of_nonneg_right (le_abs_self Kd) hr0.le
    have h3 : (2 * K0 + 4 / A + 1) * r ≤ L2 * r ^ 2 * r :=
      mul_le_mul_of_nonneg_right hr2 hr0.le
    have h4 : 4 / A * r ≥ 4 / A := by
      have : 0 ≤ 4 / A := by positivity
      nlinarith
    rw [hc3]
    rw [hK0] at h3
    have hA2 : 0 ≤ A⁻¹ := by positivity
    have hv : 4 / A ≤ 4 / A * r := by
      have : 0 ≤ 4 / A := by positivity
      nlinarith
    have e : L2 * r ^ 2 * r = L2 * r ^ 3 := by ring
    rw [e] at h3
    have hKr0 : 0 ≤ |Kd| * r := by positivity
    have e2 : (2 * (|Kd| + 1 / 2) + 4 / A + 1) * r = 2 * (|Kd| * r) + 2 * r + (4 / A) * r := by ring
    rw [e2] at h3
    have e3 : 2 / A = 4 / A / 2 := by ring
    have : 0 ≤ 4 / A := by positivity
    linarith
  calc (2 : ℝ) ≤ A * (2 / A + 1) := by
        have : A * (2 / A) = 2 := by field_simp
        nlinarith
    _ ≤ A * Real.exp (L2 * c - Kd * r - r / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hA.le
        have := Real.add_one_le_exp (L2 * c - Kd * r - r / 2)
        linarith
    _ = A * (Real.exp (-(r / 2)) * Real.exp (L2 * c - Kd * r)) := by
        rw [← Real.exp_add]; congr 2; ring
    _ ≤ A * (c ^ (-(1 / 6 : ℝ)) * Real.exp (L2 * c - Kd * r)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) hA.le
    _ = _ := by ring

lemma hbPrescribedSet_eq (D : ShellHBData) (F : HBSiteFamily D) (c : ℕ → ℝ) (n : ℕ) :
    hbPrescribedSet (H := shellHBToHermiteBiehlerData D)
      (fun (i : HbNodes (shellHBToHermiteBiehlerData D)) (n : ℕ) => F.s (c n) i.1) n =
      hbSiteSet D (F.s (c n)) := by
  ext y
  simp only [hbPrescribedSet, hbSiteSet, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i.1, i.2, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩

/-- **Prescribed-site mass at a fixed node** (`dsl:hb-clusters`(a), prescribed raw mass): for large `c`,
every crossing measure on `X_c ∪ [B(c) - η, ∞)`, `0 ≤ η ≤ 1`, has mass at least `1` at `F.s c z`. -/
theorem hb_site_mass_z (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {z : ℝ}
    (hz : z ∈ D.S) (hzt : z ≠ D.tm) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      ∀ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c - η))ᶜ = 0 →
        1 ≤ meas.ν.real {F.s c z} := by
  by_contra hnot
  have hfreq := Filter.not_eventually.1 hnot
  obtain ⟨x, hx, hfx⟩ := Filter.frequently_iff_seq_frequently.1 hfreq
  obtain ⟨φ, hφ, hPφ⟩ := Filter.extraction_of_frequently_atTop hfx
  set c : ℕ → ℝ := fun n => x (φ n) with hcdef
  have hc : Tendsto c atTop atTop := hx.comp hφ.tendsto_atTop
  have hfail : ∀ n, ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 ∧ ∃ meas : SourceCrossingMeasure C.src (c n / 12),
      meas.ν (hbSiteSet D (F.s (c n)) ∪ Ici (F.B C (c n) - η))ᶜ = 0 ∧ meas.ν.real {F.s (c n) z} < 1 := by
    intro n
    have := hPφ n
    push Not at this
    exact this
  choose η hη0 hη1 meas hmsupp hmlt using hfail
  have hs : ∀ (i : HbNodes (shellHBToHermiteBiehlerData D)) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
      |F.s (c n) i.1 - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3) := by
    intro i ε hε
    exact hc.eventually (F.s_asymp i.1 i.2.1 i.2.2 ε hε)
  have hKpos : 1 ≤ D.S.card := Finset.card_pos.2 D.S_nonempty
  set K := D.S.card with hK
  have hlt : hbZeroEnum D K < hbZeroEnum D (K - 1) := (hbZeroEnum_spec D).1 (show K - 1 < K by omega)
  set a : ℝ := (hbZeroEnum D K + hbZeroEnum D (K - 1)) / 2 with ha
  have ha_lo : hbZeroEnum D K < a := by rw [ha]; linarith
  have ha_hi : a < hbZeroEnum D (K - 1) := by rw [ha]; linarith
  have hb : hbZeroEnum D 0 < hbZeroEnum D 0 + 1 := by linarith
  set CD := shellHbClusterData D K le_rfl ha_lo ha_hi hb with hCD
  have hc3 : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hc
  have hcpos : ∀ᶠ n in atTop, 0 < c n := hc.eventually_gt_atTop 0
  have hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
    squeeze_zero' (hcpos.mono fun n hn => div_nonneg (hη0 n) (Real.rpow_nonneg hn.le _))
      (hcpos.mono fun n hn => div_le_div_of_nonneg_right (hη1 n) (Real.rpow_nonneg hn.le _))
      (tendsto_const_nhds.div_atTop hc3)
  have hτ_lb : ∀ᶠ n in atTop, constrainedThresholdS C.src (c n)
      (hbPrescribedSet (H := shellHBToHermiteBiehlerData D)
        (fun (i : HbNodes (shellHBToHermiteBiehlerData D)) (n : ℕ) => F.s (c n) i.1) n) - η n ≤
      F.B C (c n) - η n := by
    refine Eventually.of_forall fun n => ?_
    rw [hbPrescribedSet_eq]
    exact le_rfl
  have hraw := gt_hb_clusters_prescribed_raw_src C D (c := c) hc
    (s := fun (i : HbNodes (shellHBToHermiteBiehlerData D)) (n : ℕ) => F.s (c n) i.1) hs K le_rfl
    ha_lo ha_hi hb CD rfl (τ := fun n => F.B C (c n) - η n) (η := η)
    (Eventually.of_forall hη0) hη_o hτ_lb
  dsimp only at hraw
  have h12 := hraw (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := CD.hS_sub z hz
  have hmain : ∀ᶠ n in atTop,
      |(meas n).ν.real {F.s (c n) z} /
          ((2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) * C.src.ampl xiStar /
              (Real.sqrt 3 * betaTip)) * CD.ω k * (c n) ^ (-(1 / 6 : ℝ)) *
            Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n -
              (2 * Real.pi * z / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
              (Real.pi / xiStar) * (F.s (c n) z - xiBar * c n + cStar * z * (c n) ^ ((1 : ℝ) / 3)))) - 1| ≤
        1 / 2 := by
    filter_upwards [h12] with n hn
    have hsupp : (meas n).ν (hbPrescribedSet (H := shellHBToHermiteBiehlerData D)
        (fun (i : HbNodes (shellHBToHermiteBiehlerData D)) (n : ℕ) => F.s (c n) i.1) n ∪
          Ici (F.B C (c n) - η n))ᶜ = 0 := by
      rw [hbPrescribedSet_eq]; exact hmsupp n
    have := hn (meas n) hsupp ⟨z, hz, hzt⟩ k hk.symm
    exact this
  set amp : ℝ := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) * C.src.ampl xiStar /
    (Real.sqrt 3 * betaTip) with hamp
  set ω : ℝ := CD.ω k with hω
  have hω0 : 0 < ω := CD.hω_pos k
  have hm0 : ∀ n, 0 ≤ (meas n).ν.real {F.s (c n) z} := fun n => measureReal_nonneg
  -- positivity of the amplitude
  obtain ⟨n₀, hn₀, hcn₀⟩ := (hmain.and hcpos).exists
  have hA : 0 < amp * ω := by
    by_contra hneg
    push Not at hneg
    set ex := Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n₀ -
              (2 * Real.pi * z / (3 * betaTip)) * (c n₀) ^ ((1 : ℝ) / 3) +
              (Real.pi / xiStar) * (F.s (c n₀) z - xiBar * c n₀ + cStar * z * (c n₀) ^ ((1 : ℝ) / 3)))
      with hex
    have hden : amp * ω * (c n₀) ^ (-(1 / 6 : ℝ)) * ex ≤ 0 := by
      have h1 : 0 ≤ (c n₀) ^ (-(1 / 6 : ℝ)) * ex := by positivity
      calc amp * ω * (c n₀) ^ (-(1 / 6 : ℝ)) * ex = (amp * ω) * ((c n₀) ^ (-(1 / 6 : ℝ)) * ex) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg h1
    have h2 : (meas n₀).ν.real {F.s (c n₀) z} / (amp * ω * (c n₀) ^ (-(1 / 6 : ℝ)) * ex) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (hm0 n₀) hden
    have h3 := hn₀
    rw [abs_le] at h3
    linarith [h3.1]
  -- large `n`
  have hL2 : (0 : ℝ) < (2 / 3 : ℝ) * Real.arsinh 1 := by
    have := two_div_three_le_arsinh_one; positivity
  obtain ⟨c₀, hc₀, hden2⟩ := exists_den_ge_two hA hL2
    (|2 * Real.pi * z / (3 * betaTip)| + Real.pi / xiStar)
  have hs1 := hs ⟨z, hz, hzt⟩ 1 one_pos
  obtain ⟨n, hn, hsn, hcn⟩ := (hmain.and (hs1.and (hc.eventually_ge_atTop c₀))).exists
  have hcn0 : 0 < c n := lt_of_lt_of_le hc₀ hcn
  set r : ℝ := (c n) ^ ((1 : ℝ) / 3) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hcn0.le _
  have hb : |F.s (c n) z - xiBar * c n + cStar * z * r| ≤ r := by
    have h1 : F.s (c n) z - xiBar * c n + cStar * z * r =
        F.s (c n) z - levelTime (-cStar * z) (c n) := by unfold levelTime; ring
    rw [h1]
    simpa using hsn
  have hξ := xiStar_pos
  have hexp : (2 / 3 : ℝ) * Real.arsinh 1 * c n - (|2 * Real.pi * z / (3 * betaTip)| + Real.pi / xiStar) * r ≤
      (2 / 3 : ℝ) * Real.arsinh 1 * c n - (2 * Real.pi * z / (3 * betaTip)) * r +
        (Real.pi / xiStar) * (F.s (c n) z - xiBar * c n + cStar * z * r) := by
    have h1 : -(r) ≤ F.s (c n) z - xiBar * c n + cStar * z * r := (abs_le.1 hb).1
    have h2 : (Real.pi / xiStar) * (-r) ≤ (Real.pi / xiStar) * (F.s (c n) z - xiBar * c n + cStar * z * r) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : -(|2 * Real.pi * z / (3 * betaTip)|) * r ≤ -(2 * Real.pi * z / (3 * betaTip)) * r :=
      mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self _)) hr0
    nlinarith
  have hden_ge : 2 ≤ amp * ω * (c n) ^ (-(1 / 6 : ℝ)) *
      Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n -
        (2 * Real.pi * z / (3 * betaTip)) * r +
        (Real.pi / xiStar) * (F.s (c n) z - xiBar * c n + cStar * z * r)) := by
    have h1 := hden2 hcn
    have h2 : amp * ω * (c n) ^ (-(1 / 6 : ℝ)) *
        Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n - (|2 * Real.pi * z / (3 * betaTip)| + Real.pi / xiStar) * r) ≤
        amp * ω * (c n) ^ (-(1 / 6 : ℝ)) * Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n -
          (2 * Real.pi * z / (3 * betaTip)) * r +
          (Real.pi / xiStar) * (F.s (c n) z - xiBar * c n + cStar * z * r)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by positivity)
    exact h1.trans h2
  rw [abs_le] at hn
  have hdpos : 0 < amp * ω * (c n) ^ (-(1 / 6 : ℝ)) *
      Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n - (2 * Real.pi * z / (3 * betaTip)) * r +
        (Real.pi / xiStar) * (F.s (c n) z - xiBar * c n + cStar * z * r)) := by linarith
  have h5 : 1 / 2 ≤ (meas n).ν.real {F.s (c n) z} / (amp * ω * (c n) ^ (-(1 / 6 : ℝ)) *
      Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n - (2 * Real.pi * z / (3 * betaTip)) * r +
        (Real.pi / xiStar) * (F.s (c n) z - xiBar * c n + cStar * z * r))) := by linarith [hn.1]
  rw [le_div_iff₀ hdpos] at h5
  have := hmlt n
  linarith

/-- **Every prescribed site has positive integer-size mass** (`int:hb-integer`; `dsl:hb-clusters`(a),
prescribed-site conclusion): for large `c`, every crossing measure on `X_c ∪ [B(c) - η, ∞)`,
`0 ≤ η ≤ 1`, has mass at least `1` at every prescribed site `F.s c z`, `z ∈ D.S`, `z ≠ t_m`.
Common source, every strict level. -/
theorem hb_site_mass_ge_one (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      ∀ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c - η))ᶜ = 0 →
        ∀ z ∈ D.S, z ≠ D.tm → 1 ≤ meas.ν.real {F.s c z} := by
  have h : ∀ᶠ c : ℝ in atTop, ∀ z ∈ D.S, z ≠ D.tm → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      ∀ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c - η))ᶜ = 0 → 1 ≤ meas.ν.real {F.s c z} := by
    rw [Filter.eventually_all_finset]
    intro z hz
    by_cases hzt : z = D.tm
    · exact Eventually.of_forall fun c h => absurd hzt h
    · filter_upwards [hb_site_mass_z C D F hz hzt] with c hc _
      exact hc
  filter_upwards [h] with c hc η hη0 hη1 meas hsupp z hz hzt
  exact hc z hz hzt η hη0 hη1 meas hsupp

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_site_mass_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_site_mass_ge_one

end FormalResearch.ModularBootstrap.Integrality
