module

public import FormalResearch.ModularBootstrap.Mixtures.SourceClusterGeometry
public import FormalResearch.ModularBootstrap.Mixtures.SourceCardyJacobian
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Exact one-level Airy clusters for common sources

Source: `dual_spectrum_limit.tex`, Theorem E'-C (`dsl:one-level-clusters`).
The source vague limit puts an attaining measure in each node window. Complementarity
and the real zero geometry identify that measure's atoms and their multiplicities.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open Blowup ConcreteBootstrap FixedWeight FixedWeightTip Upper.Rigidity
open FormalResearch.Special FormalResearch.SignUncertainty

private def Attains (src : ShiftSource) (c : ℝ) (ν : Measure ℝ) : Prop :=
  ∃ m : SourceCrossingMeasure src (c / 12), ν = m.ν ∧ m.ν (Ici (src.T_V c))ᶜ = 0

private lemma eventually_uniform_of_sequences {X : Type*} [Nonempty X] {P Q : ℕ → X → Prop}
    (hP : ∀ᶠ n in atTop, ∃ x, P n x)
    (h : ∀ x : ℕ → X, (∀ᶠ n in atTop, P n (x n)) → ∀ᶠ n in atTop, Q n (x n)) :
    ∀ᶠ n in atTop, ∀ x, P n x → Q n x := by
  classical
  let x n := if hb : ∃ y, P n y ∧ ¬Q n y then hb.choose
    else if hp : ∃ y, P n y then hp.choose else Classical.choice inferInstance
  have hx : ∀ᶠ n in atTop, P n (x n) := by
    filter_upwards [hP] with n hn
    dsimp only [x]
    split_ifs with hb
    · exact hb.choose_spec.1
    · exact hn.choose_spec
  filter_upwards [h x hx] with n hn y hy
  by_contra hyQ
  have hb : ∃ y, P n y ∧ ¬Q n y := ⟨y, hy, hyQ⟩
  exact hb.choose_spec.2 (by simpa only [x, dite_eq_left hb] using hn)

private lemma property_of_atom {ν : Measure ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ t ∂ν, P t) {t : ℝ} (ht : 0 < ν {t}) : P t := by
  by_contra hn
  exact ht.ne' (measure_mono_null (fun _ hx => (mem_singleton_iff.mp hx).symm ▸ hn) (ae_iff.mp h))

private lemma source_node_bump (C : CommonSource) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {K : ℕ} (k : Fin K) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ j : Fin K, j ≠ k → r ≤ |airyNode j.1 - airyNode k.1|)
    (hlo : airyNode K ≤ airyNode k.1 - r) :
    ∃ f : ℝ → ℝ, Continuous f ∧
      (∀ u, |u - airyNode k.1| ≤ r / 2 → f u = 1) ∧
      (∀ u, r ≤ |u - airyNode k.1| → f u = 0) ∧
      ∀ ν : ℕ → Measure ℝ, (∀ᶠ n in atTop, Attains C.src (c n) (ν n)) →
        Tendsto (fun n => ∫ u, f u ∂(spectralMeasureSrc C.src (c n) (ν n)))
          atTop (𝓝 (airyNodeWeight k.1)) := by
  obtain ⟨f, hf, hfcs, _, hone, hzero, _⟩ := exists_bump_near (x₀ := airyNode k.1) hr
  have hone' (u : ℝ) (hu : |u - airyNode k.1| ≤ r / 2) : f u = 1 :=
    hone _ ⟨by linarith only [(abs_le.mp hu).1], by linarith only [(abs_le.mp hu).2]⟩
  have hz (u : ℝ) (hu : r ≤ |u - airyNode k.1|) : f u = 0 := by
    apply hzero
    intro hin
    exact hu.not_gt (abs_lt.mpr ⟨by linarith only [hin.1], by linarith only [hin.2]⟩)
  refine ⟨f, hf, hone', hz, fun ν hν => ?_⟩
  have hv := src_near_opt_isVagueLimit C (η := fun _ => 0) hc
    (by simp only [zero_div]; exact tendsto_const_nhds)
    (hν.mono fun n h => by simpa only [Attains, sub_zero] using h) f hf hfcs
  have hlim : ∫ u, f u ∂airyMeasure = airyNodeWeight k.1 := by
    rw [integral_airyMeasure hf (summable_of_cs hfcs _), tsum_eq_single k.1]
    · rw [hone' _ (by rw [sub_self, abs_zero]; exact (half_pos hr).le), one_mul]
    · intro j hj
      rw [hz, zero_mul]
      by_cases hjK : j < K
      · exact hsep ⟨j, hjK⟩ (fun heq => hj (congrArg Fin.val heq))
      · have hle := (airyNode_strictAnti.antitone (le_of_not_gt hjK)).trans hlo
        exact (show r ≤ -(airyNode j - airyNode k.1) by linarith only [hle]).trans (neg_le_abs _)
  rwa [hlim] at hv

/-- **Exact one-level clusters for every `CommonSource`** (`dsl:one-level-clusters`).
Parts (a) and (b) give the canonical atoms, their masses, and the local density
ratios. Zero orders are expressed in the exact Langer chart. The first-atom
equivalent uses the bounded offset `T_V(c_n) - T_*(c_n)`. -/
theorem src_one_level_clusters (C : CommonSource) (K : ℕ) (hK : 1 ≤ K) {R : ℝ}
    (hlo : |airyZero K| < R) (hhi : R < |airyZero (K + 1)|)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ∃ tStar : Fin K → ℕ → ℝ,
      (∀ k : Fin K, Tendsto (fun n => uAiry (c n) (tStar k n)) atTop (𝓝 (airyNode k.1)) ∧
        Tendsto (fun n => (tStar k n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop
          (𝓝 ((|airyNode k.1| / |airyZero 1|) * Aopt))) ∧
      (∀ hK₂ : 2 ≤ K,
        Tendsto (fun n => (tStar ⟨1, hK₂⟩ n - tStar ⟨0, hK⟩ n) / (c n) ^ ((1 : ℝ) / 3))
          atTop (𝓝 ((|airyNode 1| / |airyZero 1| - 1) * Aopt))) ∧
      (∀ᶠ n in atTop, StrictMono (fun k => tStar k n) ∧ tStar ⟨0, hK⟩ n = C.src.T_V (c n) ∧
        (∀ k : Fin K, 0 < tStar k n ∧ |uAiry (c n) (tStar k n)| ≤ R)) ∧
      (∀ᶠ n in atTop, ∀ g : ℝ → ℝ, IsSourceWeakExtremal C.src (c n) g →
        ∀ k : Fin K, g (tStar k n) = 0 ∧
          analyticOrderNatAt (psiTildeSrc C.src (c n) g) (chartUT (c n) (tStar k n) : ℂ) =
            if k.1 = 0 then 1 else 2) ∧
      (∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure C.src (c n / 12),
        m.ν (Ici (C.src.T_V (c n)))ᶜ = 0 →
        (∀ k : Fin K, 0 < m.ν {tStar k n}) ∧
        m.ν.support ∩ {t ∈ Ici (C.src.T_V (c n)) | |uAiry (c n) t| ≤ R} =
          Set.range (fun k => tStar k n)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure C.src (c n / 12),
        m.ν (Ici (C.src.T_V (c n)))ᶜ = 0 → ∀ k : Fin K,
          |spectralWeightSrc C.src (c n) (tStar k n) * (m.ν {tStar k n}).toReal -
            airyNodeWeight k.1| ≤ ε) ∧
      (∀ (k : Fin K) (hk₁ : 1 ≤ k.1) (hk₂ : k.1 + 1 < K),
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure C.src (c n / 12),
          m.ν (Ici (C.src.T_V (c n)))ᶜ = 0 →
          |(m.ν {tStar k n}).toReal /
              (2 * Real.pi * C.src.cardyV (c n / 12) (tStar k n) *
                ((tStar ⟨k.1 + 1, hk₂⟩ n - tStar ⟨k.1 - 1, by omega⟩ n) / 2)) -
            airyNodeWeight k.1 / ((|airyNode (k.1 + 1)| - |airyNode (k.1 - 1)|) / 2)| ≤ ε) ∧
      (let amp := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) *
        C.src.ampl xiStar / (Real.sqrt 3 * betaTip)
      (∃ D : ℝ, ∀ᶠ n in atTop, |C.src.T_V (c n) - TStar (c n)| ≤ D) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure C.src (c n / 12),
        m.ν (Ici (C.src.T_V (c n)))ᶜ = 0 →
        let b := C.src.T_V (c n) - TStar (c n)
        |(m.ν {tStar ⟨0, hK⟩ n}).toReal /
            (amp * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
              Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
                (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
                (Real.pi / xiStar) * b)) - 1| ≤ ε) := by
  classical
  let z := fun k : Fin K => airyNode k.1
  let k₀ : Fin K := ⟨0, hK⟩
  let a := (airyNode K - R) / 2
  let b := R + 1
  let B := fun n => C.src.T_V (c n)
  let W n := {t ∈ Ici (B n) | |uAiry (c n) t| ≤ R}
  have hR : 0 < R := (abs_nonneg _).trans_lt hlo
  have hz0 : z k₀ = airyZero 1 := rfl
  have ha0 : airyNode K < -R := by
    rw [abs_of_neg (airyZero_neg (K + 1))] at hhi
    change airyZero (K + 1) < -R
    linarith only [hhi]
  have ha : airyNode K < a := by dsimp only [a]; linarith only [ha0]
  have haR : a < -R := by dsimp only [a]; linarith only [ha0]
  have ha1 : -R < airyNode (K - 1) := by
    rw [abs_of_neg (airyZero_neg K)] at hlo
    have heq : airyNode (K - 1) = airyZero K := by unfold airyNode; congr 1; omega
    rw [heq]; linarith only [hlo]
  have hzabs (k : Fin K) : |z k| ≤ |airyZero K| := by
    have hle := airyNode_strictAnti.antitone (show (k : ℕ) ≤ K - 1 by omega)
    have heq : airyNode (K - 1) = airyZero K := by unfold airyNode; congr 1; omega
    rw [heq] at hle
    dsimp only [z]
    rw [abs_of_neg (airyNode_neg _), abs_of_neg (airyZero_neg _)]
    exact neg_le_neg hle
  have hb : airyNode 0 < b := by dsimp only [b]; linarith only [hR, airyNode_neg 0]
  let CD := airyHbClusterData K hK ha (haR.trans ha1) hb
  obtain ⟨r₀, hr₀, hwin, hsep, hgeom⟩ := source_airy_window_zero_data C CD hc
  let ρ := min r₀ ((R - |airyZero K|) / 2)
  have hρ : 0 < ρ := lt_min hr₀ (half_pos (sub_pos.mpr hlo))
  have hρle : ρ ≤ r₀ := min_le_left _ _
  have hρW (k : Fin K) {u : ℝ} (hu : |u - z k| < ρ) : |u| ≤ R := by
    have hb := abs_add_le (u - z k) (z k)
    rw [sub_add_cancel] at hb
    linarith only [hb, hu, hzabs k, min_le_right r₀ ((R - |airyZero K|) / 2), hlo]
  have hprimal : ∀ᶠ n in atTop,
      (∃ g, IsSourceWeakExtremal C.src (c n) g) ∧ (∃ ν, Attains C.src (c n) ν) :=
    (hc.eventually_ge_atTop (12 * C.a₀)).mono fun n hn =>
      ⟨(source_weakExtremal_primal C hn).1, by
        obtain ⟨m, hm⟩ := (source_weakExtremal_primal C hn).2.1
        exact ⟨m.ν, m, rfl, hm⟩⟩
  let g₀ n := if h : ∃ g, IsSourceWeakExtremal C.src (c n) g then h.choose else fun _ => 0
  let ν₀ n := if h : ∃ ν, Attains C.src (c n) ν then h.choose else 0
  have hg₀ : ∀ᶠ n in atTop, IsSourceWeakExtremal C.src (c n) (g₀ n) := hprimal.mono fun n h => by
    dsimp only [g₀]
    rw [dite_eq_left h.1]
    exact h.1.choose_spec
  have hν₀ : ∀ᶠ n in atTop, Attains C.src (c n) (ν₀ n) := hprimal.mono fun n h => by
    dsimp only [ν₀]
    rw [dite_eq_left h.2]
    exact h.2.choose_spec
  have hT := src_uAiry_T_V_tendsto C hc
  have hTpos := eventually_pos_of_uAiry_tendsto hc hT
  have hTW : ∀ᶠ n in atTop, B n ∈ W n := by
    filter_upwards [hT.eventually (ball_mem_nhds (airyZero 1) hρ)] with n hn
    have h' : |uAiry (c n) (B n) - z k₀| < ρ := by simpa only [hz0, mem_ball, Real.dist_eq] using hn
    exact ⟨le_rfl, hρW k₀ h'⟩
  have hchart (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop,
      ∀ t ∈ W n, let u := chartUT (c n) t
        0 < t ∧ virasoroDeltaChart (c n) u = t ∧ |u| ≤ virasoroAC (c n) ^ 2 ∧
        |u - uAiry (c n) t| < δ ∧ u ≤ chartUT (c n) (B n) := by
    filter_upwards [source_chartUT_window hc hR.le hδ, hTW, hTpos, hc.eventually_gt_atTop 0]
      with n hch hn hB hcn t ht
    have hpos := hB.trans_le ht.1
    obtain ⟨hΔ, hR, hdist⟩ := hch hpos ht.2
    obtain ⟨hΔB, hRB, _⟩ := hch hB hn.2
    refine ⟨hpos, hΔ, hR, hdist, ?_⟩
    apply ((virasoroDeltaChart_strictAnti hcn).le_iff_ge (abs_le.mp hRB) (abs_le.mp hR)).1
    rw [hΔ, hΔB]
    exact ht.1
  have hbump (k : Fin K) (r : ℝ) (hr : 0 < r) (hrρ : r ≤ ρ) :=
    source_node_bump C hc k hr (fun j hj => by
      have h := hsep j k hj
      change 4 * r₀ ≤ |airyNode j.1 - airyNode k.1| at h
      linarith only [h, hrρ, hρle, hr₀])
      (by
        have h := (hwin k).1
        change a < airyNode k.1 - 2 * r₀ at h
        linarith only [ha, h, hrρ, hρle, hr₀])
  let P (r : ℝ) (n : ℕ) (k : Fin K) (t : ℝ) :=
    t ∈ W n ∧ g₀ n t = 0 ∧ |chartUT (c n) t - z k| < r ∧ |uAiry (c n) t - z k| < r / 2
  have hex (r : ℝ) (hr : 0 < r) (hrρ : r ≤ ρ) :
      ∀ᶠ n in atTop, ∀ k : Fin K, ∃ t, P r n k t := by
    rw [eventually_all]
    intro k
    obtain ⟨f, hf, _, hzero, hlim⟩ := hbump k (r / 2) (half_pos hr) (by linarith only [hr, hrρ])
    have hpos := (hlim ν₀ hν₀).eventually (lt_mem_nhds (airyNodeWeight_pos k.1))
    filter_upwards [hpos, hν₀, hg₀, hTpos, hc.eventually_gt_atTop 0,
      hc.eventually_ge_atTop (12 * C.a₀), hchart (r / 2) (half_pos hr)]
      with n hpos hν hg hT hcn hca hch
    obtain ⟨m, heq, hm⟩ := hν
    rw [heq, integral_spectralMeasureSrc C hcn hca m.ν hf] at hpos
    have hae := ((source_weakExtremal_primal C hca).2.2 m hm).2 hg
    by_contra! he
    apply hpos.ne'
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae (s := Ioi (0 : ℝ)) hae] with t ht
    have hdist : r / 2 ≤ |uAiry (c n) t - z k| := by
      by_contra! ht'
      have htW : t ∈ W n := ⟨ht.1, hρW k (ht'.trans_le (by linarith only [hr, hrρ]))⟩
      have herr := (hch t htW).2.2.2.1
      have ha := abs_add_le (chartUT (c n) t - uAiry (c n) t) (uAiry (c n) t - z k)
      rw [sub_add_sub_cancel] at ha
      exact he t ⟨htW, ht.2, by linarith only [ha, ht', herr], ht'⟩
    change spectralWeightSrc C.src (c n) t * f (uAiry (c n) t) = 0
    rw [hzero _ hdist, mul_zero]
  let tStar k n := if h : ∃ t, P ρ n k t then h.choose else B n
  have hspec : ∀ᶠ n in atTop, ∀ k : Fin K, P ρ n k (tStar k n) :=
    (hex ρ hρ le_rfl).mono fun n hn k => by
      dsimp only [tStar]
      rw [dite_eq_left (hn k)]
      exact (hn k).choose_spec
  let δ := min (min (-R - a) (b - R)) (ρ / 4)
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr haR) (by dsimp only [b]; linarith)) (by positivity)
  have hch := hchart δ hδ
  have hwhole (g : ℕ → ℝ → ℝ) (hg : ∀ᶠ n in atTop, IsSourceWeakExtremal C.src (c n) (g n)) :
      ∀ᶠ n in atTop,
        (∀ t ∈ W n, g n t = 0 → ∃ k : Fin K, |chartUT (c n) t - z k| < ρ) ∧
        (∀ k : Fin K, ∀ t ∈ W n, g n t = 0 → |chartUT (c n) t - z k| < ρ →
          (∀ v ∈ W n, g n v = 0 → |chartUT (c n) v - z k| < ρ → t = v) ∧
          analyticOrderNatAt (psiTildeSrc C.src (c n) (g n)) (chartUT (c n) t : ℂ) =
            if k.1 = 0 then 1 else 2) := by
    filter_upwards [hgeom ρ hρ hρle g hg, hch, hg, hc.eventually_gt_atTop 0,
      hc.eventually_ge_atTop (12 * C.a₀)] with n ⟨hoff, hun, hord⟩ hch hg hcn hca
    have hM : 0 < C.src.cardyNorm (c n / 12) (g n) := hg.2.1 ▸ zero_lt_one
    have hzero (t : ℝ) (ht : t ∈ W n) (htg : g n t = 0) :
        psiTildeSrc C.src (c n) (g n) (chartUT (c n) t : ℂ) = 0 := by
      obtain ⟨_, heq, hr, _, _⟩ := hch t ht
      apply (psiTildeSrc_zero_iff hcn (by linarith only [hca]) hg.1 hM hr).2
      rwa [heq]
    refine ⟨fun t ht h0 => ?_, fun k t ht h0 hnear => ?_⟩
    · apply hoff _ _ (hzero t ht h0)
      have hd := abs_lt.mp (hch t ht).2.2.2.1
      have hu := abs_le.mp ht.2
      have hl : δ ≤ -R - a := (min_le_left _ _).trans (min_le_left _ _)
      have hu' : δ ≤ b - R := (min_le_left _ _).trans (min_le_right _ _)
      change a ≤ chartUT (c n) t ∧ chartUT (c n) t ≤ b
      exact ⟨by linarith only [hd.1, hu.1, hl], by linarith only [hd.2, hu.2, hu']⟩
    · refine ⟨fun v hv hv0 hvnear => ?_, ?_⟩
      · have heq := hun k _ _ hnear hvnear (hch t ht).2.2.2.2 (hch v hv).2.2.2.2
          (hzero t ht h0) (hzero v hv hv0)
        rw [← (hch t ht).2.1, ← (hch v hv).2.1, heq]
      · have h := hord k _ hnear (hch t ht).2.2.2.2 (hzero t ht h0)
        have heq : CD.z k = HermiteBiehlerData.airy.tm ↔ k.1 = 0 := by
          change z k = z k₀ ↔ _
          exact ⟨fun hh => airyNode_strictAnti.injective hh,
            fun hh => congrArg z (Fin.ext hh)⟩
        rw [if_congr heq rfl rfl] at h
        exact h
  have hunique := hwhole g₀ hg₀
  have hlim (k : Fin K) : Tendsto (fun n => uAiry (c n) (tStar k n)) atTop (𝓝 (z k)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let r := min ρ ε
    have hr := lt_min hρ hε
    have hrρ : r ≤ ρ := min_le_left _ _
    filter_upwards [hex r hr hrρ, hspec, hunique] with n hex hsp hu
    obtain ⟨t, htW, ht0, htnear, htAiry⟩ := hex k
    obtain ⟨htsW, hts0, htsnear, _⟩ := hsp k
    have he := ((hu.2 k _ htsW hts0 htsnear).1 t htW ht0 (htnear.trans_le hrρ))
    rw [Real.dist_eq, he]
    exact htAiry.trans_le (by have hrε : r ≤ ε := min_le_right _ _; linarith only [hr, hrε])
  have hpos : ∀ᶠ n in atTop, ∀ k : Fin K, 0 < tStar k n :=
    (hspec.and hch).mono fun n h k => (h.2 _ (h.1 k).1).1
  have hmono : ∀ᶠ n in atTop, StrictMono (fun k => tStar k n) := by
    filter_upwards [hspec, hc.eventually_gt_atTop 0] with n hs hcn i j hij
    have hijz : z j < z i := airyNode_strictAnti hij
    have hsij := hsep i j hij.ne
    change 4 * r₀ ≤ |z i - z j| at hsij
    rw [abs_of_pos (sub_pos.mpr hijz)] at hsij
    have hi := (abs_lt.mp (hs i).2.2.2).1
    have hj := (abs_lt.mp (hs j).2.2.2).2
    by_contra! h
    have hA := uAiry_antitone hcn h
    linarith only [hA, hi, hj, hsij, hρle, hρ]
  have hTnear := (chartUT_tendsto_of_uAiry hc hTpos hT).eventually (ball_mem_nhds (airyZero 1) hρ)
  have hTerm : ∀ᶠ n in atTop, tStar k₀ n = B n := by
    filter_upwards [hspec, hTW, hunique, hg₀, hTnear, hν₀, hc.eventually_ge_atTop (12 * C.a₀)]
      with n hs hTW hu hg hT hν hca
    obtain ⟨m, _, hm⟩ := hν
    obtain ⟨hatom, hae⟩ := (source_weakExtremal_primal C hca).2.2 m hm
    have hzero := (property_of_atom (hae hg) hatom).2
    have hnear : |chartUT (c n) (B n) - z k₀| < ρ := by
      simpa only [hz0, mem_ball, Real.dist_eq] using hT
    exact (hu.2 k₀ _ (hs k₀).1 (hs k₀).2.1 (hs k₀).2.2.1).1 _ hTW hzero hnear
  have hlocate : ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure C.src (c n / 12),
      m.ν (Ici (B n))ᶜ = 0 → m.ν.support ∩ W n ⊆ Set.range (fun k => tStar k n) := by
    filter_upwards [hspec, hg₀, hunique, hTpos, hc.eventually_ge_atTop (12 * C.a₀)] with n hs hg hu hB hca m hm
    let Z := Ici (B n) ∩ (g₀ n) ⁻¹' {0}
    have hcont : ContinuousOn (g₀ n) (Ici (B n)) := hg.1.cont.mono (Ici_subset_Ici.2 hB.le)
    have hZ : IsClosed Z := hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
    have hae := ((source_weakExtremal_primal C hca).2.2 m hm).2 hg
    have hsupp := Measure.support_subset_of_isClosed hZ (show ∀ᵐ t ∂m.ν, t ∈ Z from hae)
    intro t ht
    have hzero : g₀ n t = 0 := (hsupp ht.1).2
    obtain ⟨k, hk⟩ := hu.1 t ht.2 hzero
    exact ⟨k, (hu.2 k t ht.2 hzero hk).1 _ (hs k).1 (hs k).2.1 (hs k).2.2.1 |>.symm⟩
  have hnull : ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure C.src (c n / 12),
      m.ν (Ici (B n))ᶜ = 0 → m.ν (W n \ Set.range (fun k => tStar k n)) = 0 := by
    filter_upwards [hlocate] with n hn m hm
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [m.ν.support_mem_ae] with t ht hbad
    exact hbad.2 (hn m hm ⟨ht, hbad.1⟩)
  have hnorm (k : Fin K) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ ν, Attains C.src (c n) ν →
        |spectralWeightSrc C.src (c n) (tStar k n) * (ν {tStar k n}).toReal - airyNodeWeight k.1|
          ≤ ε := by
    apply eventually_uniform_of_sequences (hprimal.mono fun _ h => h.2)
    intro ν hν
    obtain ⟨f, hf, hone, hzero, hb⟩ := hbump k (ρ / 2) (half_pos hρ) (by linarith only [hρ])
    have heq : ∀ᶠ n in atTop,
        ∫ u, f u ∂(spectralMeasureSrc C.src (c n) (ν n)) =
          spectralWeightSrc C.src (c n) (tStar k n) * (ν n {tStar k n}).toReal := by
      have hclose := (hlim k).eventually (ball_mem_nhds (z k) (show 0 < ρ / 2 / 2 by positivity))
      filter_upwards [hν, hnull, hspec, hpos, hclose, hc.eventually_gt_atTop 0,
        hc.eventually_ge_atTop (12 * C.a₀)] with n hν hnull hs hpos hclose hcn hca
      obtain ⟨m, heqm, hm⟩ := hν
      rw [heqm, integral_spectralMeasureSrc C hcn hca m.ν hf]
      have hνT : ∀ᵐ t ∂m.ν, B n ≤ t := measure_eq_zero_iff_ae_notMem.mp hm |>.mono
        (fun _ h => Set.notMem_compl_iff.mp h)
      have hnull' := measure_eq_zero_iff_ae_notMem.mp (hnull m hm)
      have hsub : m.ν ((Ioi (0 : ℝ) ∩
          {t | spectralWeightSrc C.src (c n) t * f (uAiry (c n) t) ≠ 0}) \ {tStar k n}) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hνT, hnull'] with t ht hn hbad
        have hft : f (uAiry (c n) t) ≠ 0 := fun h0 => hbad.1.2 (by rw [h0, mul_zero])
        have hnear : |uAiry (c n) t - z k| < ρ / 2 := lt_of_not_ge fun hn => hft (hzero _ hn)
        have htW : t ∈ W n := ⟨ht, hρW k (hnear.trans_le (by linarith only [hρ]))⟩
        have htR : t ∈ Set.range (fun j => tStar j n) := by
          by_contra hnot
          exact hn ⟨htW, hnot⟩
        obtain ⟨j, rfl⟩ := htR
        have hjk : j ≠ k := fun h => hbad.2 (mem_singleton_iff.mpr (congrArg (fun j => tStar j n) h))
        have hsep' := hsep j k hjk
        change 4 * r₀ ≤ |z j - z k| at hsep'
        have herr := abs_add_le (z j - uAiry (c n) (tStar j n)) (uAiry (c n) (tStar j n) - z k)
        rw [sub_add_sub_cancel] at herr
        have hd := (hs j).2.2.2
        change |uAiry (c n) (tStar j n) - z j| < ρ / 2 at hd
        rw [abs_sub_comm (z j) (uAiry (c n) (tStar j n))] at herr
        linarith only [herr, hd, hnear, hsep', hρle, hρ]
      rw [setIntegral_Ioi_of_singleton (hpos k) _ hsub]
      have hcl : |uAiry (c n) (tStar k n) - z k| ≤ ρ / 2 / 2 := by
        rw [Real.dist_eq] at hclose
        exact hclose.le
      rw [hone _ hcl, mul_one, mul_comm]
    have h := (hb ν hν).congr' heq
    filter_upwards [h.eventually (ball_mem_nhds _ hε)] with n hn
    rw [Real.dist_eq] at hn
    exact hn.le
  have hweights (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      ∀ m : SourceCrossingMeasure C.src (c n / 12), m.ν (Ici (B n))ᶜ = 0 →
        ∀ k : Fin K, |spectralWeightSrc C.src (c n) (tStar k n) * (m.ν {tStar k n}).toReal -
          airyNodeWeight k.1| ≤ ε := by
    filter_upwards [eventually_all.2 (fun k => hnorm k ε hε)] with n hn m hm k
    exact hn k m.ν ⟨m, rfl, hm⟩
  have hatoms : ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure C.src (c n / 12),
      m.ν (Ici (B n))ᶜ = 0 → ∀ k : Fin K, 0 < m.ν {tStar k n} := by
    filter_upwards [eventually_all.2 (fun k => hnorm k _ (half_pos (airyNodeWeight_pos k.1)))]
      with n hn m hm k
    by_contra! h0
    have h := hn k m.ν ⟨m, rfl, hm⟩
    rw [nonpos_iff_eq_zero.mp h0, ENNReal.toReal_zero, mul_zero,
      zero_sub, abs_neg, abs_of_pos (airyNodeWeight_pos k.1)] at h
    linarith only [h, airyNodeWeight_pos k.1]
  have hzeros : ∀ᶠ n in atTop, ∀ g : ℝ → ℝ, IsSourceWeakExtremal C.src (c n) g →
      ∀ k : Fin K, g (tStar k n) = 0 ∧
        analyticOrderNatAt (psiTildeSrc C.src (c n) g) (chartUT (c n) (tStar k n) : ℂ) =
          if k.1 = 0 then 1 else 2 := by
    apply eventually_uniform_of_sequences (hprimal.mono fun _ h => h.1)
    intro g hg
    filter_upwards [hspec, hwhole g hg, hν₀, hatoms, hg, hc.eventually_ge_atTop (12 * C.a₀)]
      with n hs hw hν hat hg hca k
    obtain ⟨m, _, hm⟩ := hν
    have hae := ((source_weakExtremal_primal C hca).2.2 m hm).2 hg
    have hg0 := (property_of_atom hae (hat m hm k)).2
    exact ⟨hg0, (hw.2 k _ (hs k).1 hg0 (hs k).2.2.1).2⟩
  have hseq (k : Fin K) (ν : ℕ → Measure ℝ) (hν : ∀ᶠ n in atTop, Attains C.src (c n) (ν n)) :
      Tendsto (fun n => spectralWeightSrc C.src (c n) (tStar k n) * (ν n {tStar k n}).toReal)
        atTop (𝓝 (airyNodeWeight k.1)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hnorm k (ε / 2) (half_pos hε), hν] with n hn hν
    rw [Real.dist_eq]
    exact (hn _ hν).trans_lt (half_lt_self hε)
  refine ⟨tStar, fun k => ⟨hlim k, ?_⟩, ?_, ?_, hzeros, ?_, hweights, ?_, ?_⟩
  · have h := tendsto_position_of_uAiry hc (hlim k)
    have heq : -cStar * z k = (|airyNode k.1| / |airyZero 1|) * Aopt := by
      unfold Aopt
      dsimp only [z]
      rw [abs_of_neg (airyNode_neg _), abs_of_neg (airyZero_neg 1)]
      field_simp [(airyZero_neg 1).ne]
    rwa [heq] at h
  · intro hK₂
    have h := (tendsto_position_of_uAiry hc (hlim ⟨1, hK₂⟩)).sub
      (tendsto_position_of_uAiry hc (hlim k₀))
    change Tendsto _ atTop (𝓝 (-cStar * airyNode 1 - -cStar * airyZero 1)) at h
    have hconst : -cStar * airyNode 1 - -cStar * airyZero 1 =
        (|airyNode 1| / |airyZero 1| - 1) * Aopt := by
      unfold Aopt
      rw [abs_of_neg (airyNode_neg 1), abs_of_neg (airyZero_neg 1)]
      field_simp [(airyZero_neg 1).ne]
      ring
    rw [hconst] at h
    exact h.congr fun n => by ring
  · filter_upwards [hmono, hTerm, hpos, hspec] with n hm hT hp hs
    exact ⟨hm, hT, fun k => ⟨hp k, (hs k).1.2⟩⟩
  · filter_upwards [hatoms, hlocate, hspec] with n ha hl hs m hm
    refine ⟨ha m hm, Subset.antisymm (hl m hm) ?_⟩
    rintro _ ⟨k, rfl⟩
    refine ⟨(Measure.mem_support_iff_forall _).2 ?_, (hs k).1⟩
    intro U hU
    exact (ha m hm k).trans_le (measure_mono (singleton_subset_iff.2 (mem_of_mem_nhds hU)))
  · intro k hk₁ hk₂ ε hε
    let kNext : Fin K := ⟨k.1 + 1, hk₂⟩
    let kPrev : Fin K := ⟨k.1 - 1, by omega⟩
    let gap := (|z kNext| - |z kPrev|) / 2
    let d n := (tStar kNext n - tStar kPrev n) / 2
    have hgap : 0 < gap := by
      have hlt : z kNext < z kPrev := airyNode_strictAnti (by change k.1 - 1 < k.1 + 1; omega)
      change 0 < (|airyNode (k.1 + 1)| - |airyNode (k.1 - 1)|) / 2
      rw [abs_of_neg (airyNode_neg _), abs_of_neg (airyNode_neg _)]
      change airyNode (k.1 + 1) < airyNode (k.1 - 1) at hlt
      linarith only [hlt]
    have hd : Tendsto (fun n => d n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 (cStar * gap)) := by
      have h := ((tendsto_position_of_uAiry hc (hlim kNext)).sub
        (tendsto_position_of_uAiry hc (hlim kPrev))).div_const 2
      have heq : (-cStar * z kNext - -cStar * z kPrev) / 2 = cStar * gap := by
        dsimp only [gap]
        rw [abs_of_neg (show z kNext < 0 from airyNode_neg _), abs_of_neg (show z kPrev < 0 from airyNode_neg _)]
        ring
      rw [heq] at h
      exact h.congr (fun n => by dsimp only [d]; ring)
    have hj : Tendsto (fun n => jAiry (c n) (tStar k n) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 cStar) := by
      have h := ((sqrt_energy_tendsto_of_uAiry hc (hlim k)).const_mul 2).div_const (3 * betaTip)
      refine h.congr' ?_
      filter_upwards [hc.eventually_gt_atTop 0] with n hn
      unfold jAiry
      field_simp [(Real.rpow_pos_of_pos hn (1 / 3 : ℝ)).ne']
    have hjd : Tendsto (fun n => jAiry (c n) (tStar k n) / d n) atTop (𝓝 (1 / gap)) := by
      have h := hj.div hd (mul_pos cStar_pos hgap).ne'
      have heq : cStar / (cStar * gap) = 1 / gap := by field_simp [cStar_pos.ne', hgap.ne']
      rw [heq] at h
      refine h.congr' ?_
      filter_upwards [hc.eventually_gt_atTop 0] with n hcn
      exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hcn (1 / 3 : ℝ)).ne' _ _
    let P n (ν : Measure ℝ) :=
      |(ν {tStar k n}).toReal / (2 * Real.pi * C.src.cardyV (c n / 12) (tStar k n) * d n) -
        airyNodeWeight k.1 / gap| ≤ ε
    have hu : ∀ᶠ n in atTop, ∀ ν, Attains C.src (c n) ν → P n ν := by
      apply eventually_uniform_of_sequences (hprimal.mono fun _ h => h.2)
      intro ν hν
      have h := (hseq k ν hν).mul hjd
      rw [← div_eq_mul_one_div] at h
      have heq : ∀ᶠ n in atTop,
          spectralWeightSrc C.src (c n) (tStar k n) * (ν n {tStar k n}).toReal *
              (jAiry (c n) (tStar k n) / d n) =
            (ν n {tStar k n}).toReal / (2 * Real.pi * C.src.cardyV (c n / 12) (tStar k n) * d n) := by
        filter_upwards [hpos, hmono, hc.eventually_gt_atTop 0, hc.eventually_ge_atTop (12 * C.a₀)]
          with n hn hs hcn hca
        have hJ := (jAiry_pos hcn (hn k)).ne'
        have hV := ((C.at_ (show C.a₀ ≤ c n / 12 by linarith only [hca])).pos_V (hn k)).ne'
        have hd : d n ≠ 0 := by
          have hlt := hs (show kPrev < kNext by change k.1 - 1 < k.1 + 1; omega)
          exact (half_pos (sub_pos.mpr hlt)).ne'
        unfold spectralWeightSrc
        field_simp [hJ, hV, hd, Real.pi_ne_zero]
      filter_upwards [(h.congr' heq).eventually (ball_mem_nhds _ hε)] with n hn
      rw [Real.dist_eq] at hn
      exact hn.le
    filter_upwards [hu] with n hn m hm
    exact hn m.ν ⟨m, rfl, hm⟩
  · dsimp only
    constructor
    · obtain ⟨c₀, Dlo, Dhi, _, _, _, hc₀⟩ := pmix_o1_common C
      refine ⟨max Dlo Dhi, ?_⟩
      filter_upwards [hc.eventually_ge_atTop c₀] with n hn
      obtain ⟨hl, hmid, hu, _⟩ := hc₀ hn
      exact abs_le.mpr ⟨by linarith only [hl, hmid, le_max_left Dlo Dhi],
        by linarith only [hu, le_max_right Dlo Dhi]⟩
    · intro ε hε
      let amp := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) *
        C.src.ampl xiStar / (Real.sqrt 3 * betaTip)
      let e n := (c n) ^ (-(1 / 6 : ℝ)) *
              Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
                (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
                (Real.pi / xiStar) * (B n - TStar (c n)))
      let J n := 2 * Real.pi * C.src.cardyV (c n / 12) (B n) * jAiry (c n) (B n)
      have hJ : Tendsto (fun n => J n / (amp * e n)) atTop (𝓝 1) := by
        have h := src_cardyV_mul_jAiry_asymp C hc hT
        dsimp only at h
        have hcoef : cStar * airyZero 1 = -Aopt := by
          unfold Aopt
          rw [abs_of_neg (airyZero_neg 1)]
          ring
        rw [hcoef] at h
        have hsign : (2 * Real.pi * |airyZero 1| / (3 * betaTip)) =
            -(2 * Real.pi * airyZero 1 / (3 * betaTip)) := by
          rw [abs_of_neg (airyZero_neg 1)]
          ring
        refine h.congr (fun n => ?_)
        dsimp only [J, amp, e, B, TStar]
        rw [hsign, ← mul_assoc]
        congr 3
        ring
      let P n (ν : Measure ℝ) := |(ν {tStar k₀ n}).toReal / (amp * airyNodeWeight 0 * e n) - 1| ≤ ε
      have hu : ∀ᶠ n in atTop, ∀ ν, Attains C.src (c n) ν → P n ν := by
        apply eventually_uniform_of_sequences (hprimal.mono fun _ h => h.2)
        intro ν hν
        have hω := (airyNodeWeight_pos 0).ne'
        have h := ((hseq k₀ ν hν).div_const (airyNodeWeight 0)).mul hJ
        change Tendsto _ atTop (𝓝 ((airyNodeWeight 0 / airyNodeWeight 0) * 1)) at h
        rw [div_self hω, mul_one] at h
        have heq : ∀ᶠ n in atTop,
            (spectralWeightSrc C.src (c n) (tStar k₀ n) * (ν n {tStar k₀ n}).toReal / airyNodeWeight 0) *
              (J n / (amp * e n)) =
            (ν n {tStar k₀ n}).toReal / (amp * airyNodeWeight 0 * e n) := by
          filter_upwards [hTerm, hTpos, hc.eventually_gt_atTop 0, hc.eventually_ge_atTop (12 * C.a₀)]
            with n hn ht hcn hca
          rw [hn]
          have hV : C.src.cardyV (c n / 12) (B n) ≠ 0 :=
            ((C.at_ (show C.a₀ ≤ c n / 12 by linarith only [hca])).pos_V ht).ne'
          have hj : jAiry (c n) (B n) ≠ 0 := (jAiry_pos hcn ht).ne'
          dsimp only [J, spectralWeightSrc]
          change (1 / (2 * Real.pi * C.src.cardyV (c n / 12) (B n) * jAiry (c n) (B n)) *
            (ν n {B n}).toReal / airyNodeWeight 0) *
            (2 * Real.pi * C.src.cardyV (c n / 12) (B n) * jAiry (c n) (B n) / (amp * e n)) = _
          field_simp [hV, hj, Real.pi_ne_zero]
        filter_upwards [(h.congr' heq).eventually (ball_mem_nhds _ hε)] with n hn
        rw [Real.dist_eq] at hn
        exact hn.le
      filter_upwards [hu] with n hn m hm
      have h := hn m.ν ⟨m, rfl, hm⟩
      simpa only [P, e, B, amp, k₀, mul_assoc] using h

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_one_level_clusters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_one_level_clusters

end FormalResearch.ModularBootstrap.Mixtures
