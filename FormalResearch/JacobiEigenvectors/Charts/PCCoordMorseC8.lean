module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordAnalytic
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordOuter

/-!
# Higher-regularity (`C^8` / `C^n`) Morse coordinate and outer model action inversion

Upgrades two WP4 building blocks to arbitrary / `C^8` regularity without editing the
existing `C^3`/`C^5` headlines:

* `exists_morse_pc_data_C8`: from `PrincipalReg F K 11`, constructs the 1D Morse coordinate
  `t, x_of_t ∈ JointC ... 9` and dispersion weights `Kf, Kα ∈ JointC ... 8` (feeding
  `exists_moser_pc_coord_JointC` at order `n = 6`, which needs `n + 2 = 8`).
* `exists_modelOutInv_Cn`: for any `1 ≤ n`, constructs the `JointC ... n` inverse of the
  model outer action `modelOutAct z_lo m`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

/-- Second-order Taylor remainder at `0` when `g'(0) = 0`. -/
private lemma taylor_zero_quad' {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc (-r) r)) (hg'0 : derivWithin g (Icc (-r) r) 0 = 0)
    {x : ℝ} (hx : x ∈ Icc (-r) r) :
    g 0 - g x = x ^ 2 * ∫ s in (0 : ℝ)..1,
      (1 - s) * (-iteratedDerivWithin 2 g (Icc (-r) r) (s * x)) := by
  have hud := uniqueDiffOn_Icc (by linarith : -r < r)
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, s * x ∈ Icc (-r) r := fun s hs => by
    constructor <;> nlinarith [hs.1, hs.2, hx.1, hx.2]
  set g' := derivWithin g (Icc (-r) r)
  set g'' := iteratedDerivWithin 2 g (Icc (-r) r)
  have hg'_cd : ContDiffOn ℝ 1 g' (Icc (-r) r) := hg.derivWithin hud (by norm_num)
  have hg''_cont : ContinuousOn g'' (Icc (-r) r) :=
    hg.continuousOn_iteratedDerivWithin (by norm_num) hud
  set F : ℝ → ℝ := fun s => g (s * x) + (1 - s) * x * g' (s * x)
  have hF_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F ((1 - s) * x ^ 2 * g'' (s * x)) (Icc 0 1) s := by
    intro s hs
    have hlin : HasDerivWithinAt (fun s => s * x) x (Icc 0 1) s := by
      simpa using (hasDerivWithinAt_id s (Icc 0 1)).mul_const x
    have hg1 : HasDerivWithinAt g (g' (s * x)) (Icc (-r) r) (s * x) :=
      ((hg.of_le (by norm_num)).differentiableOn one_ne_zero (s * x) (hmaps s hs)).hasDerivWithinAt
    have hg2 : HasDerivWithinAt g' (g'' (s * x)) (Icc (-r) r) (s * x) := by
      have hd := (hg'_cd.differentiableOn one_ne_zero (s * x) (hmaps s hs)).hasDerivWithinAt
      have heq : derivWithin g' (Icc (-r) r) (s * x) = g'' (s * x) := by
        dsimp only [g', g'']
        rw [congrFun (iteratedDerivWithin_succ' (n := 1) (f := g) (s := Icc (-r) r)) (s * x), iteratedDerivWithin_one]
      rwa [heq] at hd
    have hcomp1 : HasDerivWithinAt (fun s => g (s * x)) (g' (s * x) * x) (Icc 0 1) s := by
      simpa only [Function.comp_def] using hg1.comp s hlin hmaps
    have hcomp2 : HasDerivWithinAt (fun s => g' (s * x)) (g'' (s * x) * x) (Icc 0 1) s := by
      simpa only [Function.comp_def] using hg2.comp s hlin hmaps
    have hcoef : HasDerivWithinAt (fun s => (1 - s) * x) (-x) (Icc 0 1) s := by
      simpa using ((hasDerivWithinAt_id s (Icc 0 1)).const_sub 1).mul_const x
    have htot := hcomp1.add (hcoef.mul hcomp2)
    refine htot.congr_deriv ?_; ring
  have hint : IntervalIntegrable (fun s => (1 - s) * x ^ 2 * g'' (s * x)) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine (by fun_prop : ContinuousOn (fun s => (1 - s) * x ^ 2) (Icc 0 1)).mul ?_
    exact hg''_cont.comp (by fun_prop) hmaps
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (HasDerivWithinAt.continuousOn hF_d)
    (fun s hs => (hF_d s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hint
  have hF1 : F 1 = g x := by simp [F]
  have hF0 : F 0 = g 0 := by simp [F, hg'0]
  rw [hF1, hF0] at hftc
  have hrhs : ∫ s in (0 : ℝ)..1, (1 - s) * x ^ 2 * g'' (s * x) =
      -(x ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * (-g'' (s * x))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun s _ => by ring)
  linarith

private lemma exists_morse_H_C9 {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hKne : K.Nonempty) (hH : HypOn F K) (hR : PrincipalReg F K 11)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (hucη : ∀ μ ∈ K, 0 < uc μ - 2 * η ∧ uc μ + 2 * η < F.L) :
    ∃ (r_u h_lo h_hi MH' e_lo e_hi : ℝ) (H : Par → ℝ → ℝ),
      0 < r_u ∧ r_u ≤ η / 4 ∧ 0 < h_lo ∧ h_lo < h_hi ∧ 0 < MH' ∧ r_u ≤ h_lo / MH' ∧
      0 < e_lo ∧ e_lo < e_hi ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-2 * η) (2 * η), E0 F.L (F.G 0 μ) (uc μ + x) ∈ Icc e_lo e_hi) ∧
      JointC K (-2 * η) (2 * η) 11 (fun μ x => E0 F.L (F.G 0 μ) (uc μ + x)) ∧
      JointC K (-r_u) r_u 9 H ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, H μ x ∈ Icc h_lo h_hi) ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, |derivWithin (H μ) (Icc (-r_u) r_u) x| ≤ MH') ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u,
        F.bandHi μ - fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x) = x ^ 2 * H μ x) := by
  have hR2 : PrincipalReg F K 2 :=
    ⟨⟨fun μ hμ => (hR.1.1 μ hμ).of_le (by norm_num), fun i hi => hR.1.2 i (by omega)⟩,
     ⟨fun μ hμ => (hR.2.1 μ hμ).of_le (by norm_num), fun i hi => hR.2.2 i (by omega)⟩⟩
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  obtain ⟨gstar, hHg⟩ := hH
  have h2η : -2 * η < 2 * η := by linarith
  have hE0_cont : ContinuousOn (fun p : Par × ℝ => E0 F.L (F.G 0 p.1) (uc p.1 + p.2))
      (K ×ˢ Icc (-2 * η) (2 * η)) := by
    have hG0 : ContinuousOn (fun p : Par × ℝ => F.G 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
      simpa only [iteratedDerivWithin_zero] using hR.1.2 0 (Nat.zero_le 11)
    have huc_prod : ContinuousOn (fun p : Par × ℝ => uc p.1) (K ×ˢ Icc (-2 * η) (2 * η)) :=
      huc_cont.comp continuousOn_fst (fun p hp => hp.1)
    have hucx : ContinuousOn (fun p : Par × ℝ => uc p.1 + p.2) (K ×ˢ Icc (-2 * η) (2 * η)) :=
      huc_prod.add continuousOn_snd
    have hshift : ContinuousOn (fun p : Par × ℝ => (p.1, uc p.1 + p.2)) (K ×ˢ Icc (-2 * η) (2 * η)) :=
      continuousOn_fst.prodMk hucx
    have hmaps : MapsTo (fun p : Par × ℝ => (p.1, uc p.1 + p.2)) (K ×ˢ Icc (-2 * η) (2 * η)) (K ×ˢ Icc 0 F.L) := by
      rintro ⟨μ, x⟩ ⟨hμ, hx⟩
      have h1 := hucη μ hμ
      exact ⟨hμ, by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩
    exact (hucx.mul (continuousOn_const.sub hucx)).mul (hG0.comp hshift hmaps)
  have hE0_pos : ∀ p ∈ K ×ˢ Icc (-2 * η) (2 * η), 0 < E0 F.L (F.G 0 p.1) (uc p.1 + p.2) := by
    rintro ⟨μ, x⟩ ⟨hμ, hx⟩
    have h1 := hucη μ hμ
    have hu_in : uc μ + x ∈ Icc 0 F.L := ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩
    have hGpos : 0 < F.G 0 μ (uc μ + x) :=
      lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb _ hu_in)
    have hu0 : 0 < uc μ + x := by linarith [hx.1, h1.1]
    have huL : 0 < F.L - (uc μ + x) := by linarith [hx.2, h1.2]
    dsimp only [E0]; positivity
  have hK2η_comp : IsCompact (K ×ˢ Icc (-2 * η) (2 * η)) := hK.prod isCompact_Icc
  have hK2η_ne : (K ×ˢ Icc (-2 * η) (2 * η)).Nonempty :=
    hKne.prod ⟨0, by constructor <;> linarith⟩
  obtain ⟨pE, hpE_mem, hpE_min⟩ := hK2η_comp.exists_isMinOn hK2η_ne hE0_cont
  set e_lo := E0 F.L (F.G 0 pE.1) (uc pE.1 + pE.2)
  have he_lo_pos : 0 < e_lo := hE0_pos pE hpE_mem
  have hE0_lb : ∀ μ ∈ K, ∀ x ∈ Icc (-2 * η) (2 * η), e_lo ≤ E0 F.L (F.G 0 μ) (uc μ + x) :=
    fun μ hμ x hx => isMinOn_iff.mp hpE_min (μ, x) ⟨hμ, hx⟩
  have hsh_J : JointC K (-2 * η) (2 * η) 11 (fun μ x => uc μ + x) :=
    (JointC.const h2η 11 huc_cont).add h2η (JointC.id h2η 11)
  have hG0_J : JointC K (-2 * η) (2 * η) 11 (fun μ x => F.G 0 μ (uc μ + x)) :=
    JointC.comp h2η F.L_pos (⟨hR.1.1, hR.1.2⟩ : JointC K 0 F.L 11 (F.G 0)) hsh_J (fun μ hμ x hx => by
      have h1 := hucη μ hμ; exact ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩)
  have hB0_J : JointC K (-2 * η) (2 * η) 11 (fun μ x => F.B 0 μ (uc μ + x)) :=
    JointC.comp h2η F.L_pos (⟨hR.2.1, hR.2.2⟩ : JointC K 0 F.L 11 (F.B 0)) hsh_J (fun μ hμ x hx => by
      have h1 := hucη μ hμ; exact ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩)
  have hE0_J : JointC K (-2 * η) (2 * η) 11 (fun μ x => E0 F.L (F.G 0 μ) (uc μ + x)) :=
    (hsh_J.mul h2η ((JointC.const h2η 11 (continuousOn_const (c := F.L))).sub h2η hsh_J)).mul h2η hG0_J
  obtain ⟨pEmax, hpEmax_mem, hpEmax⟩ := hK2η_comp.exists_isMaxOn hK2η_ne hE0_cont
  set e_hi := E0 F.L (F.G 0 pEmax.1) (uc pEmax.1 + pEmax.2) + 1
  have he_lt : e_lo < e_hi := by
    have : e_lo ≤ E0 F.L (F.G 0 pEmax.1) (uc pEmax.1 + pEmax.2) := hE0_lb pEmax.1 hpEmax_mem.1 pEmax.2 hpEmax_mem.2
    dsimp only [e_hi]; linarith
  have hE0_maps : ∀ μ ∈ K, ∀ x ∈ Icc (-2 * η) (2 * η),
      E0 F.L (F.G 0 μ) (uc μ + x) ∈ Icc e_lo e_hi := fun μ hμ x hx =>
    ⟨hE0_lb μ hμ x hx, by have := isMaxOn_iff.mp hpEmax (μ, x) ⟨hμ, hx⟩; dsimp only [e_hi]; linarith⟩
  have hsqrtE0_J : JointC K (-2 * η) (2 * η) 11 (fun μ x => Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))) :=
    JointC.comp_fixed h2η he_lt (contDiffOn_sqrt_pos he_lo_pos 11) hE0_J hE0_maps
  set fPlus_c : Par → ℝ → ℝ := fun μ x => fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x)
  have hfPlus_J : JointC K (-2 * η) (2 * η) 11 fPlus_c :=
    hB0_J.add h2η ((JointC.const h2η 11 (continuousOn_const (c := (2 : ℝ)))).mul h2η hsqrtE0_J)
  obtain ⟨fpp, hfpp_def⟩ : ∃ fpp : Par → ℝ → ℝ,
      ∀ μ x, fpp μ x = iteratedDerivWithin 2 (fPlus_c μ) (Icc (-2 * η) (2 * η)) x :=
    ⟨fun μ x => iteratedDerivWithin 2 (fPlus_c μ) (Icc (-2 * η) (2 * η)) x, fun _ _ => rfl⟩
  have hfpp_J : JointC K (-2 * η) (2 * η) 9 fpp := by
    have h1 := hfPlus_J.deriv' h2η
    have h2 := h1.deriv' h2η
    exact JointC.congr (g := fpp) h2 (fun μ _ x _ => by
      rw [hfpp_def, congrFun (iteratedDerivWithin_succ' (n := 1) (f := fPlus_c μ) (s := Icc (-2 * η) (2 * η))) x,
        iteratedDerivWithin_one])
  set H : Par → ℝ → ℝ := fun μ x => ∫ s in (0 : ℝ)..1, (1 - s) * (-fpp μ (s * x))
  have hH_J : JointC K (-2 * η) (2 * η) 9 H := by
    have hfpp_p : JointC (K ×ˢ Icc (0 : ℝ) 1) (-2 * η) (2 * η) 9 (fun p x => fpp p.1 x) :=
      hfpp_J.lift_fst
    have hsx_p : JointC (K ×ˢ Icc (0 : ℝ) 1) (-2 * η) (2 * η) 9 (fun p x => p.2 * x) :=
      (JointC.const h2η 9 continuousOn_snd).mul h2η (JointC.id h2η 9)
    have hcomp_p : JointC (K ×ˢ Icc (0 : ℝ) 1) (-2 * η) (2 * η) 9 (fun p x => fpp p.1 (p.2 * x)) :=
      hfpp_p.comp h2η h2η hsx_p (fun p hp x hx => by
        constructor <;> nlinarith [hp.2.1, hp.2.2, hx.1, hx.2])
    have h1ms : JointC (K ×ˢ Icc (0 : ℝ) 1) (-2 * η) (2 * η) 9 (fun p _ => 1 - p.2) :=
      JointC.const h2η 9 (continuousOn_const.sub continuousOn_snd)
    exact JointC.integral_unit h2η (h1ms.mul h2η (hcomp_p.neg h2η))
  have hf'_zero : ∀ μ ∈ K, derivWithin (fPlus_c μ) (Icc (-2 * η) (2 * η)) 0 = 0 := by
    intro μ hμ
    have hmax : IsLocalMax (fPlus_c μ) 0 := by
      filter_upwards [Icc_mem_nhds (by linarith : -2 * η < 0) (by linarith : (0 : ℝ) < 2 * η)] with x hx
      have h1 := hucη μ hμ
      have hu_in : uc μ + x ∈ Icc 0 F.L := ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩
      dsimp only [fPlus_c]
      rw [add_zero, (huc_spec μ hμ).2.2]
      have hbd : BddAbove (fPlus F.L (F.G 0 μ) (F.B 0 μ) '' Icc 0 F.L) :=
        (isCompact_Icc.image_of_continuousOn
          ((hR.2.1 μ hμ).continuousOn.add (continuousOn_const.mul
            ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (hR.1.1 μ hμ).continuousOn).sqrt))).bddAbove
      exact le_csSup hbd ⟨uc μ + x, hu_in, rfl⟩
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))]
    exact hmax.deriv_eq_zero
  have hH0_pos : ∀ μ ∈ K, 0 < H μ 0 := by
    intro μ hμ
    obtain ⟨uc', huc'0, huc'L, huc'_uniq, hfpp_neg⟩ := (hHg μ hμ).H3p
    have huc_eq : uc μ = uc' := (huc'_uniq (uc μ) ⟨(huc_spec μ hμ).1.le, (huc_spec μ hμ).2.1.le⟩).mp
      (huc_spec μ hμ).2.2
    have hnhds : Icc (-2 * η) (2 * η) ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
    have hfpp0 : fpp μ 0 = deriv (deriv (fPlus F.L (F.G 0 μ) (F.B 0 μ))) (uc μ) := by
      rw [hfpp_def, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc h2η)
        (((hfPlus_J.1 μ hμ).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 11)).contDiffAt hnhds) (by constructor <;> linarith)]
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fPlus_c μ) = fun x => deriv (fPlus F.L (F.G 0 μ) (F.B 0 μ)) (uc μ + x) := by
        ext x; exact deriv_comp_const_add (fPlus F.L (F.G 0 μ) (F.B 0 μ)) (uc μ) x
      rw [hd1]
      simpa only [add_zero] using deriv_comp_const_add (deriv (fPlus F.L (F.G 0 μ) (F.B 0 μ))) (uc μ) 0
    have hH0_eq : H μ 0 = -fpp μ 0 / 2 := by
      dsimp only [H]
      simp only [mul_zero]
      rw [intervalIntegral.integral_mul_const]
      have hint : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_id,
          intervalIntegral.integral_const, integral_id]
        norm_num
      rw [hint]; ring
    rw [hH0_eq, hfpp0, huc_eq]; linarith
  have hH0_cont : ContinuousOn (fun μ => H μ 0) K :=
    hH_J.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) (fun μ hμ => ⟨hμ, by constructor <;> linarith⟩)
  obtain ⟨μH, hμH_mem, hμH_min⟩ := hK.exists_isMinOn hKne hH0_cont
  set h0_min := H μH 0
  have hh0_pos : 0 < h0_min := hH0_pos μH hμH_mem
  have hH'_cont : ContinuousOn (fun p : Par × ℝ => |derivWithin (H p.1) (Icc (-2 * η) (2 * η)) p.2|)
      (K ×ˢ Icc (-2 * η) (2 * η)) :=
    (hH_J.2 1 (by omega)).abs.congr (fun p _ => by simp only [iteratedDerivWithin_one])
  obtain ⟨pH', _, hpH'_max⟩ := hK2η_comp.exists_isMaxOn hK2η_ne hH'_cont
  set MH' := |derivWithin (H pH'.1) (Icc (-2 * η) (2 * η)) pH'.2| + 1
  have hMH'_pos : 0 < MH' := by dsimp only [MH']; positivity
  set r_u1 := min (η / 4) (h0_min / (2 * MH'))
  have hr_u1_pos : 0 < r_u1 := lt_min (by positivity) (by positivity)
  have hH_lb1 : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u1) r_u1, h0_min / 2 ≤ H μ x := by
    intro μ hμ x hx
    have hx2 : x ∈ Icc (-2 * η) (2 * η) := ⟨by linarith [hx.1, min_le_left (η / 4) (h0_min / (2 * MH'))],
      by linarith [hx.2, min_le_left (η / 4) (h0_min / (2 * MH'))]⟩
    have h02 : (0 : ℝ) ∈ Icc (-2 * η) (2 * η) := ⟨by linarith, by linarith⟩
    have hlip : ∀ y ∈ Icc (-2 * η) (2 * η), ‖derivWithin (H μ) (Icc (-2 * η) (2 * η)) y‖ ≤ MH' := fun y hy => by
      rw [Real.norm_eq_abs]
      have := isMaxOn_iff.mp hpH'_max (μ, y) ⟨hμ, hy⟩
      dsimp only [MH']; linarith
    have hdist : |H μ x - H μ 0| ≤ MH' * |x| := by
      have hdiff := (hH_J.1 μ hμ).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 9) |>.differentiableOn one_ne_zero
      have hbd := Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff hlip (convex_Icc _ _) h02 hx2
      simpa only [Real.norm_eq_abs, sub_zero] using hbd
    have h1 : |x| ≤ h0_min / (2 * MH') := abs_le.mpr
      ⟨by linarith [hx.1, min_le_right (η / 4) (h0_min / (2 * MH'))],
       by linarith [hx.2, min_le_right (η / 4) (h0_min / (2 * MH'))]⟩
    have h2 : MH' * |x| ≤ h0_min / 2 := by
      calc MH' * |x| ≤ MH' * (h0_min / (2 * MH')) := mul_le_mul_of_nonneg_left h1 hMH'_pos.le
        _ = h0_min / 2 := by field_simp
    have h3 : h0_min ≤ H μ 0 := isMinOn_iff.mp hμH_min μ hμ
    linarith [(abs_le.mp (hdist.trans h2)).1, h3]
  set h_lo := h0_min / 2
  have hh_lo_pos : 0 < h_lo := half_pos hh0_pos
  set r_u := min r_u1 (h_lo / MH')
  have hr_u_pos : 0 < r_u := lt_min hr_u1_pos (by positivity)
  have hr_u_le : r_u ≤ η / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hru_lt : -r_u < r_u := by linarith
  have hH_lb : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, h_lo ≤ H μ x := fun μ hμ x hx =>
    hH_lb1 μ hμ x ⟨by linarith [hx.1, min_le_left r_u1 (h_lo / MH')],
      by linarith [hx.2, min_le_left r_u1 (h_lo / MH')]⟩
  have hH_Jru : JointC K (-r_u) r_u 9 H :=
    hH_J.subinterval hru_lt (by linarith) (by linarith)
  obtain ⟨pHmax, hpHmax_mem, hpHmax⟩ := (hK.prod (isCompact_Icc (a := -r_u) (b := r_u))).exists_isMaxOn
    (hKne.prod ⟨0, by constructor <;> linarith⟩) hH_Jru.continuousOn
  set h_hi := H pHmax.1 pHmax.2 + 1
  have hh_lt : h_lo < h_hi := by
    have : h_lo ≤ H pHmax.1 pHmax.2 := hH_lb pHmax.1 hpHmax_mem.1 pHmax.2 hpHmax_mem.2
    dsimp only [h_hi]; linarith
  have hH_maps : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, H μ x ∈ Icc h_lo h_hi := fun μ hμ x hx =>
    ⟨hH_lb μ hμ x hx, by have := isMaxOn_iff.mp hpHmax (μ, x) ⟨hμ, hx⟩; dsimp only [h_hi]; linarith⟩
  have hH'_bd_ru : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, |derivWithin (H μ) (Icc (-r_u) r_u) x| ≤ MH' := by
    intro μ hμ x hx
    have hH'_eq : derivWithin (H μ) (Icc (-r_u) r_u) x = derivWithin (H μ) (Icc (-2 * η) (2 * η)) x := by
      simpa only [iteratedDerivWithin_one] using
        iteratedDerivWithin_Icc_subset (n := 1) hru_lt h2η (Icc_subset_Icc (by linarith) (by linarith))
          ((hH_J.1 μ hμ).of_le (by norm_num)) hx
    rw [hH'_eq]
    have := isMaxOn_iff.mp hpH'_max (μ, x) ⟨hμ, by constructor <;> linarith [hx.1, hx.2]⟩
    dsimp only [MH']; linarith
  have hH_tay : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u,
      F.bandHi μ - fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x) = x ^ 2 * H μ x := by
    intro μ hμ x hx
    have hneg : (-2 * η : ℝ) = -(2 * η) := neg_mul 2 η
    have hx2 : x ∈ Icc (-(2 * η)) (2 * η) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have htay := taylor_zero_quad' (by linarith : 0 < 2 * η)
      (hneg ▸ (hfPlus_J.1 μ hμ).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 11))
      (hneg ▸ hf'_zero μ hμ) hx2
    have h0 : fPlus_c μ 0 = F.bandHi μ := by
      dsimp only [fPlus_c]; rw [add_zero]; exact (huc_spec μ hμ).2.2
    rw [h0] at htay
    have hHeq : H μ x = ∫ s in (0 : ℝ)..1, (1 - s) * (-iteratedDerivWithin 2 (fPlus_c μ) (Icc (-(2 * η)) (2 * η)) (s * x)) := by
      dsimp only [H]; rw [← hneg]; refine intervalIntegral.integral_congr (fun s _ => by rw [hfpp_def])
    rw [hHeq]; exact htay
  exact ⟨r_u, h_lo, h_hi, MH', e_lo, e_hi, H,
    hr_u_pos, hr_u_le, hh_lo_pos, hh_lt, hMH'_pos, min_le_right _ _,
    he_lo_pos, he_lt, hE0_maps, hE0_J, hH_Jru, hH_maps, hH'_bd_ru, hH_tay⟩

private lemma exists_morse_coord_t_C9 {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hKne : K.Nonempty) (hH : HypOn F K) (hR : PrincipalReg F K 11)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (hucη : ∀ μ ∈ K, 0 < uc μ - 2 * η ∧ uc μ + 2 * η < F.L) :
    ∃ (r_u R c_t e_lo e_hi : ℝ) (t x_of_t : Par → ℝ → ℝ),
      0 < r_u ∧ r_u ≤ η / 4 ∧ 0 < R ∧ 0 < c_t ∧ 0 < e_lo ∧ e_lo < e_hi ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-2 * η) (2 * η), E0 F.L (F.G 0 μ) (uc μ + x) ∈ Icc e_lo e_hi) ∧
      JointC K (-2 * η) (2 * η) 11 (fun μ x => E0 F.L (F.G 0 μ) (uc μ + x)) ∧
      JointC K (-r_u) r_u 9 t ∧
      (∀ μ ∈ K, t μ 0 = 0) ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, c_t ≤ derivWithin (t μ) (Icc (-r_u) r_u) x) ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u,
        F.bandHi μ - fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x) = t μ x ^ 2) ∧
      JointC K (-R) R 9 x_of_t ∧
      (∀ μ ∈ K, x_of_t μ 0 = 0) ∧
      (∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, x_of_t μ τ ∈ Ioo (-r_u) r_u ∧ t μ (x_of_t μ τ) = τ) ∧
      (∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, 0 < derivWithin (x_of_t μ) (Icc (-R) R) τ) := by
  obtain ⟨r_u, h_lo, h_hi, MH', e_lo, e_hi, H,
      hr_u_pos, hr_u_le, hh_lo_pos, hh_lt, hMH'_pos, hr_u_MH',
      he_lo_pos, he_lt, hE0_maps, hE0_J, hH_Jru, hH_maps, hH'_bd_ru, hH_tay⟩ :=
    exists_morse_H_C9 F hK hKne hH hR hη uc huc_spec hucη
  have hru_lt : -r_u < r_u := by linarith
  have hH_lb : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, h_lo ≤ H μ x := fun μ hμ x hx => (hH_maps μ hμ x hx).1
  have hsqrtH_J : JointC K (-r_u) r_u 9 (fun μ x => Real.sqrt (H μ x)) :=
    JointC.comp_fixed hru_lt hh_lt (contDiffOn_sqrt_pos hh_lo_pos 9) hH_Jru hH_maps
  set t : Par → ℝ → ℝ := fun μ x => x * Real.sqrt (H μ x)
  have ht_J : JointC K (-r_u) r_u 9 t := (JointC.id hru_lt 9).mul hru_lt hsqrtH_J
  have ht_zero : ∀ μ ∈ K, t μ 0 = 0 := fun _ _ => by simp [t]
  set c_t := Real.sqrt h_lo / 2
  have hc_t_pos : 0 < c_t := by positivity
  have ht'_lb : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, c_t ≤ derivWithin (t μ) (Icc (-r_u) r_u) x := by
    intro μ hμ x hx
    have hHpos : 0 < H μ x := lt_of_lt_of_le hh_lo_pos (hH_lb μ hμ x hx)
    have hHd : HasDerivWithinAt (H μ) (derivWithin (H μ) (Icc (-r_u) r_u) x) (Icc (-r_u) r_u) x :=
      ((hH_Jru.1 μ hμ).of_le (by norm_num)).differentiableOn one_ne_zero x hx |>.hasDerivWithinAt
    have hsqd : HasDerivWithinAt (fun y => Real.sqrt (H μ y))
        (derivWithin (H μ) (Icc (-r_u) r_u) x / (2 * Real.sqrt (H μ x))) (Icc (-r_u) r_u) x :=
      hHd.sqrt hHpos.ne'
    have htd : HasDerivWithinAt (t μ) (1 * Real.sqrt (H μ x) + x * (derivWithin (H μ) (Icc (-r_u) r_u) x / (2 * Real.sqrt (H μ x)))) (Icc (-r_u) r_u) x :=
      (hasDerivWithinAt_id x (Icc (-r_u) r_u)).mul hsqd
    rw [htd.derivWithin (uniqueDiffOn_Icc hru_lt x hx), one_mul]
    have hH'_bd : |derivWithin (H μ) (Icc (-r_u) r_u) x| ≤ MH' := hH'_bd_ru μ hμ x hx
    have hx_bd : |x| ≤ h_lo / MH' := abs_le.mpr ⟨by linarith [hx.1, hr_u_MH'], by linarith [hx.2, hr_u_MH']⟩
    have hterm : |x * (derivWithin (H μ) (Icc (-r_u) r_u) x / (2 * Real.sqrt (H μ x)))| ≤
        Real.sqrt (H μ x) / 2 := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (H μ x))]
      have h1 : |x| * |derivWithin (H μ) (Icc (-r_u) r_u) x| ≤ h_lo := by
        calc |x| * |derivWithin (H μ) (Icc (-r_u) r_u) x| ≤ (h_lo / MH') * MH' :=
              mul_le_mul hx_bd hH'_bd (abs_nonneg _) (by positivity)
          _ = h_lo := by field_simp
      have h2 : h_lo ≤ H μ x := hH_lb μ hμ x hx
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsq : Real.sqrt (H μ x) * Real.sqrt (H μ x) = H μ x := Real.mul_self_sqrt hHpos.le
      nlinarith
    have hsq_lo : Real.sqrt h_lo ≤ Real.sqrt (H μ x) := Real.sqrt_le_sqrt (hH_lb μ hμ x hx)
    dsimp only [c_t]; linarith [(abs_le.mp hterm).1, hsq_lo]
  have ht_sq : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u,
      F.bandHi μ - fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x) = t μ x ^ 2 := by
    intro μ hμ x hx
    dsimp only [t]
    rw [mul_pow, Real.sq_sqrt (lt_of_lt_of_le hh_lo_pos (hH_lb μ hμ x hx)).le]
    exact hH_tay μ hμ x hx
  set R := c_t * r_u / 2
  have hR_pos : 0 < R := by positivity
  have hR_lt : -R < R := by linarith
  have ht_strict : ∀ μ ∈ K, StrictMonoOn (t μ) (Icc (-r_u) r_u) := fun μ hμ =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (ht_J.1 μ hμ).continuousOn (fun x hx => by
      rw [interior_Icc] at hx
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact lt_of_lt_of_le hc_t_pos (ht'_lb μ hμ x ⟨hx.1.le, hx.2.le⟩))
  have ht_diff : ∀ μ ∈ K, ∀ x₁ ∈ Icc (-r_u) r_u, ∀ x₂ ∈ Icc (-r_u) r_u, x₁ ≤ x₂ →
      c_t * (x₂ - x₁) ≤ t μ x₂ - t μ x₁ := by
    intro μ hμ x₁ hx₁ x₂ hx₂ hle
    rcases hle.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (t μ) (deriv (t μ)) hlt
      ((ht_J.1 μ hμ).continuousOn.mono (Icc_subset_Icc hx₁.1 hx₂.2))
      (fun z hz => by
        have hnh : Icc (-r_u) r_u ∈ 𝓝 z := Icc_mem_nhds (lt_of_le_of_lt hx₁.1 hz.1) (lt_of_lt_of_le hz.2 hx₂.2)
        have hd := (((ht_J.1 μ hμ).of_le (by norm_num)).differentiableOn one_ne_zero z
          ⟨(lt_of_le_of_lt hx₁.1 hz.1).le, (lt_of_lt_of_le hz.2 hx₂.2).le⟩).hasDerivWithinAt.hasDerivAt hnh
        rwa [derivWithin_of_mem_nhds hnh] at hd)
    have hξ_nh : Icc (-r_u) r_u ∈ 𝓝 ξ := Icc_mem_nhds (lt_of_le_of_lt hx₁.1 hξ.1) (lt_of_lt_of_le hξ.2 hx₂.2)
    have hξ_lb : c_t ≤ deriv (t μ) ξ := by
      rw [← derivWithin_of_mem_nhds hξ_nh]
      exact ht'_lb μ hμ ξ ⟨(lt_of_le_of_lt hx₁.1 hξ.1).le, (lt_of_lt_of_le hξ.2 hx₂.2).le⟩
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
    nlinarith
  have ht_surj : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, ∃ x ∈ Ioo (-r_u) r_u, t μ x = τ := by
    intro μ hμ τ hτ
    have hlo : t μ (-r_u) < τ := by
      have h1 := ht_diff μ hμ (-r_u) (left_mem_Icc.mpr hru_lt.le) 0 ⟨by linarith, by linarith⟩ (by linarith)
      rw [ht_zero μ hμ] at h1
      have h2 := hτ.1; dsimp only [R] at h2; nlinarith [hc_t_pos, hr_u_pos]
    have hhi : τ < t μ r_u := by
      have h1 := ht_diff μ hμ 0 ⟨by linarith, by linarith⟩ r_u (right_mem_Icc.mpr hru_lt.le) (by linarith)
      rw [ht_zero μ hμ] at h1
      have h2 := hτ.2; dsimp only [R] at h2; nlinarith [hc_t_pos, hr_u_pos]
    obtain ⟨x, hx_mem, htx⟩ := intermediate_value_Icc hru_lt.le (ht_J.1 μ hμ).continuousOn ⟨hlo.le, hhi.le⟩
    refine ⟨x, ⟨lt_of_le_of_ne hx_mem.1 (fun h => by rw [← h] at htx; linarith),
      lt_of_le_of_ne hx_mem.2 (fun h => by rw [h] at htx; linarith)⟩, htx⟩
  have hsurj' : ∀ μ τ, ∃ x : ℝ, (μ ∈ K ∧ τ ∈ Icc (-R) R) → x ∈ Ioo (-r_u) r_u ∧ t μ x = τ := by
    intro μ τ
    by_cases h : μ ∈ K ∧ τ ∈ Icc (-R) R
    · obtain ⟨x, hx1, hx2⟩ := ht_surj μ h.1 τ h.2
      exact ⟨x, fun _ => ⟨hx1, hx2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose x_of_t hx_spec using hsurj'
  have hx_mem : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, x_of_t μ τ ∈ Ioo (-r_u) r_u := fun μ hμ τ hτ =>
    (hx_spec μ τ ⟨hμ, hτ⟩).1
  have htx_eq : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, t μ (x_of_t μ τ) = τ := fun μ hμ τ hτ =>
    (hx_spec μ τ ⟨hμ, hτ⟩).2
  have hx_zero : ∀ μ ∈ K, x_of_t μ 0 = 0 := fun μ hμ => by
    have h0R : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
    have hm := hx_mem μ hμ 0 h0R
    exact (ht_strict μ hμ).injOn ⟨hm.1.le, hm.2.le⟩ ⟨by linarith, by linarith⟩
      ((htx_eq μ hμ 0 h0R).trans (ht_zero μ hμ).symm)
  have hx_cont : ContinuousOn (fun p : Par × ℝ => x_of_t p.1 p.2) (K ×ˢ Icc (-R) R) := by
    intro ⟨μ0, τ0⟩ ⟨hμ0, hτ0⟩
    show Tendsto (fun p : Par × ℝ => x_of_t p.1 p.2) (𝓝[K ×ˢ Icc (-R) R] (μ0, τ0)) (𝓝 (x_of_t μ0 τ0))
    rw [Metric.tendsto_nhds]
    intro ε hε
    set x0 := x_of_t μ0 τ0
    have hx0_icc : x0 ∈ Icc (-r_u) r_u := ⟨(hx_mem μ0 hμ0 τ0 hτ0).1.le, (hx_mem μ0 hμ0 τ0 hτ0).2.le⟩
    have ht_c : ContinuousWithinAt (fun μ => t μ x0) K μ0 :=
      (ht_J.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun μ hμ => ⟨hμ, hx0_icc⟩)) μ0 hμ0
    have hev_μ : ∀ᶠ μ in 𝓝[K] μ0, |t μ x0 - t μ0 x0| < c_t * ε / 2 :=
      Metric.tendsto_nhds.mp ht_c (c_t * ε / 2) (by positivity)
    have hev_τ : ∀ᶠ τ in 𝓝[Icc (-R) R] τ0, |τ - τ0| < c_t * ε / 2 :=
      Metric.tendsto_nhds.mp continuousWithinAt_id (c_t * ε / 2) (by positivity)
    have hprod : ∀ᶠ p : Par × ℝ in 𝓝[K ×ˢ Icc (-R) R] (μ0, τ0),
        |t p.1 x0 - t μ0 x0| < c_t * ε / 2 ∧ |p.2 - τ0| < c_t * ε / 2 := by
      rw [nhdsWithin_prod_eq]; exact hev_μ.prod_mk hev_τ
    filter_upwards [hprod, self_mem_nhdsWithin] with ⟨μ, τ⟩ ⟨h1, h2⟩ ⟨hμ, hτ⟩
    have hxm : x_of_t μ τ ∈ Icc (-r_u) r_u := ⟨(hx_mem μ hμ τ hτ).1.le, (hx_mem μ hμ τ hτ).2.le⟩
    have hdiff : c_t * |x_of_t μ τ - x0| ≤ |t μ (x_of_t μ τ) - t μ x0| := by
      rcases le_total (x_of_t μ τ) x0 with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have h := ht_diff μ hμ (x_of_t μ τ) hxm x0 hx0_icc hle
        rw [abs_sub_comm]; exact h.trans (le_abs_self _)
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact (ht_diff μ hμ x0 hx0_icc (x_of_t μ τ) hxm hle).trans (le_abs_self _)
    have htri : |t μ (x_of_t μ τ) - t μ x0| < c_t * ε := by
      rw [htx_eq μ hμ τ hτ]
      have h0 : t μ0 x0 = τ0 := htx_eq μ0 hμ0 τ0 hτ0
      have h1' : |t μ x0 - τ0| < c_t * ε / 2 := by simpa only [h0] using h1
      have h2' : |τ - τ0| < c_t * ε / 2 := h2
      have := abs_add_le (τ - τ0) (τ0 - t μ x0)
      rw [show τ - τ0 + (τ0 - t μ x0) = τ - t μ x0 by ring, abs_sub_comm τ0] at this
      linarith
    rw [Real.dist_eq]; nlinarith
  obtain ⟨hx_J, hx_deriv⟩ := JointC.inv1D hru_lt hR_lt (by norm_num : 1 ≤ 9) ht_J
    (fun μ hμ x hx => lt_of_lt_of_le hc_t_pos (ht'_lb μ hμ x hx)) hx_mem htx_eq hx_cont
  have hx'_pos : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, 0 < derivWithin (x_of_t μ) (Icc (-R) R) τ := by
    intro μ hμ τ hτ
    rw [hx_deriv μ hμ τ hτ]
    exact inv_pos.mpr (lt_of_lt_of_le hc_t_pos
      (ht'_lb μ hμ (x_of_t μ τ) ⟨(hx_mem μ hμ τ hτ).1.le, (hx_mem μ hμ τ hτ).2.le⟩))
  exact ⟨r_u, R, c_t, e_lo, e_hi, t, x_of_t,
    hr_u_pos, hr_u_le, hR_pos, hc_t_pos, he_lo_pos, he_lt,
    hE0_maps, hE0_J, ht_J, ht_zero, ht'_lb, ht_sq, hx_J, hx_zero,
    fun μ hμ τ hτ => ⟨hx_mem μ hμ τ hτ, htx_eq μ hμ τ hτ⟩, hx'_pos⟩

/-- Constructs the 1D Morse coordinate `t, x_of_t ∈ JointC ... 9` and smooth positive dispersion
factor `Kf, Kα ∈ JointC ... 8` from `PrincipalReg F K 11`. -/
theorem exists_morse_pc_data_C8 {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hR : PrincipalReg F K 11)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (hucη : ∀ μ ∈ K, 0 < uc μ - 2 * η ∧ uc μ + 2 * η < F.L) :
    ∃ (r_u R δ_K k_lo c_t e_lo : ℝ) (t x_of_t : Par → ℝ → ℝ) (Kf Kα : Par → ℝ → ℝ → ℝ),
      0 < r_u ∧ r_u ≤ η / 4 ∧ 0 < R ∧ 0 < δ_K ∧ 0 < k_lo ∧ 0 < c_t ∧ 0 < e_lo ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-2 * η) (2 * η), e_lo ≤ E0 F.L (F.G 0 μ) (uc μ + x)) ∧
      JointC K (-r_u) r_u 9 t ∧
      (∀ μ ∈ K, t μ 0 = 0) ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, c_t ≤ derivWithin (t μ) (Icc (-r_u) r_u) x) ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u,
        F.bandHi μ - fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x) = t μ x ^ 2) ∧
      JointC K (-R) R 9 x_of_t ∧
      (∀ μ ∈ K, x_of_t μ 0 = 0) ∧
      (∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, x_of_t μ τ ∈ Ioo (-r_u) r_u ∧ t μ (x_of_t μ τ) = τ) ∧
      (∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, 0 < derivWithin (x_of_t μ) (Icc (-R) R) τ) ∧
      JointC (K ×ˢ Icc (-δ_K) δ_K) (-R) R 8 (fun p τ => Kf p.1 p.2 τ) ∧
      JointC (K ×ˢ Icc (-δ_K) δ_K) (-R) R 8 (fun p τ => Kα p.1 p.2 τ) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-δ_K) δ_K, ∀ τ ∈ Icc (-R) R, k_lo ≤ Kf μ α τ) ∧
      (∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, ∀ α ∈ Icc (-δ_K) δ_K,
        HasDerivWithinAt (fun α' => Kf μ α' τ) (Kα μ α τ) (Icc (-δ_K) δ_K) α) ∧
      (∀ μ ∈ K, ∀ j < 8, ∀ α ∈ Icc (-δ_K) δ_K,
        HasDerivWithinAt (fun β => iteratedDerivWithin j (Kf μ β) (Icc (-R) R) 0)
          (iteratedDerivWithin j (Kα μ α) (Icc (-R) R) 0) (Icc (-δ_K) δ_K) α) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-δ_K) δ_K, ∀ τ ∈ Icc (-R) R,
        let u := uc μ + x_of_t μ τ
        let X := F.bandHi μ - α
        let Υ := (X - F.B 0 μ u) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) u))
        (α ≤ τ ^ 2 → Real.sqrt (τ ^ 2 - α) * Kf μ α τ =
          arccoshR Υ * derivWithin (x_of_t μ) (Icc (-R) R) τ ∧ 1 ≤ Υ) ∧
        (τ ^ 2 ≤ α → Real.sqrt (α - τ ^ 2) * Kf μ α τ =
          Real.arccos Υ * derivWithin (x_of_t μ) (Icc (-R) R) τ ∧ -1 < Υ ∧ Υ ≤ 1)) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-δ_K) δ_K, ∀ τ ∈ Icc (-R) R,
        Kf μ α τ = derivWithin (x_of_t μ) (Icc (-R) R) τ *
          (E0 F.L (F.G 0 μ) (uc μ + x_of_t μ τ)) ^ (-(1 / 4 : ℝ)) *
          pcA ((τ ^ 2 - α) / Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x_of_t μ τ)))) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨η / 4, 1, 1, 1, 1, 1, fun _ x => x, fun _ τ => τ,
      fun _ _ _ => 1, fun _ _ _ => 0,
      by positivity, le_rfl, one_pos, one_pos, one_pos, one_pos, one_pos,
      by simp, ⟨by simp, fun i _ => by simp⟩, by simp, by simp, by simp,
      ⟨by simp, fun i _ => by simp⟩, by simp, by simp, by simp,
      ⟨by simp, fun i _ => by simp⟩, ⟨by simp, fun i _ => by simp⟩,
      by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨r_u, R, c_t, e_lo, e_hi, t, x_of_t,
      hr_u_pos, hr_u_le, hR_pos, hc_t_pos, he_lo_pos, he_lt,
      hE0_maps, hE0_J, ht_J, ht_zero, ht'_lb, ht_sq, hx_J, hx_zero, hx_inv, hx'_pos⟩ :=
    exists_morse_coord_t_C9 F hK hKne hH hR hη uc huc_spec hucη
  have hx_mem : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, x_of_t μ τ ∈ Ioo (-r_u) r_u := fun μ hμ τ hτ => (hx_inv μ hμ τ hτ).1
  have htx_eq : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, t μ (x_of_t μ τ) = τ := fun μ hμ τ hτ => (hx_inv μ hμ τ hτ).2
  have hE0_lb : ∀ μ ∈ K, ∀ x ∈ Icc (-2 * η) (2 * η), e_lo ≤ E0 F.L (F.G 0 μ) (uc μ + x) :=
    fun μ hμ x hx => (hE0_maps μ hμ x hx).1
  have hR_lt : -R < R := by linarith
  have h2η : -2 * η < 2 * η := by linarith
  set δ_K := 2 * Real.sqrt e_lo
  have hδ_K_pos : 0 < δ_K := by positivity
  set E0t : Par → ℝ → ℝ := fun μ τ => E0 F.L (F.G 0 μ) (uc μ + x_of_t μ τ)
  have hE0t_J : JointC K (-R) R 9 E0t :=
    (hE0_J.of_le (by omega)).comp hR_lt h2η hx_J (fun μ hμ τ hτ => by
      have hm := hx_mem μ hμ τ hτ; constructor <;> linarith [hm.1, hm.2])
  have hE0t_maps : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, E0t μ τ ∈ Icc e_lo e_hi := fun μ hμ τ hτ =>
    hE0_maps μ hμ (x_of_t μ τ) (by have hm := hx_mem μ hμ τ hτ; constructor <;> linarith [hm.1, hm.2])
  set v_lo : ℝ := -3
  set v_hi : ℝ := (R ^ 2 + δ_K) / Real.sqrt e_lo + 1
  have hv_lt : v_lo < v_hi := by
    dsimp only [v_lo, v_hi]
    linarith [div_nonneg (show 0 ≤ R ^ 2 + δ_K by positivity) (Real.sqrt_nonneg e_lo)]
  have hv_maps : ∀ μ ∈ K, ∀ α ∈ Icc (-δ_K) δ_K, ∀ τ ∈ Icc (-R) R,
      (τ ^ 2 - α) / Real.sqrt (E0t μ τ) ∈ Icc v_lo v_hi := by
    intro μ hμ α hα τ hτ
    have hsqE : Real.sqrt e_lo ≤ Real.sqrt (E0t μ τ) := Real.sqrt_le_sqrt (hE0t_maps μ hμ τ hτ).1
    have hsqE_pos : 0 < Real.sqrt (E0t μ τ) := lt_of_lt_of_le (by positivity) hsqE
    constructor
    · dsimp only [v_lo]; rw [le_div_iff₀ hsqE_pos]; nlinarith [sq_nonneg τ, hα.2]
    · dsimp only [v_hi]
      have h1 : τ ^ 2 - α ≤ R ^ 2 + δ_K := by nlinarith [hτ.1, hτ.2, hα.1]
      have h2 : (τ ^ 2 - α) / Real.sqrt (E0t μ τ) ≤ (R ^ 2 + δ_K) / Real.sqrt e_lo :=
        div_le_div₀ (by positivity) h1 (by positivity) hsqE
      linarith
  have hpcA_cd9 : ContDiffOn ℝ (9 : WithTop ℕ∞) pcA (Icc v_lo v_hi) :=
    pcA_contDiffOn (by norm_num : (-4 : ℝ) < v_lo) hv_lt 9
  set pcA' : ℝ → ℝ := derivWithin pcA (Icc v_lo v_hi)
  have hpcA'_cd8 : ContDiffOn ℝ (8 : WithTop ℕ∞) pcA' (Icc v_lo v_hi) :=
    hpcA_cd9.derivWithin (uniqueDiffOn_Icc hv_lt) (by norm_num)
  set KP := K ×ˢ Icc (-δ_K) δ_K
  have hx'_J : JointC KP (-R) R 8 (fun p τ => derivWithin (x_of_t p.1) (Icc (-R) R) τ) :=
    (hx_J.deriv' hR_lt).lift_fst
  have hE0t_p14 : JointC KP (-R) R 8 (fun p τ => (E0t p.1 τ) ^ (-(1 / 4 : ℝ))) :=
    (JointC.comp_fixed hR_lt he_lt (contDiffOn_rpow_const_pos he_lo_pos 8)
      (hE0t_J.of_le (by omega)) hE0t_maps).lift_fst
  have hE0t_p12 : JointC KP (-R) R 8 (fun p τ => (E0t p.1 τ) ^ (-(1 / 2 : ℝ))) :=
    (JointC.comp_fixed hR_lt he_lt (contDiffOn_rpow_const_pos he_lo_pos 8)
      (hE0t_J.of_le (by omega)) hE0t_maps).lift_fst
  have hE0t_p34 : JointC KP (-R) R 8 (fun p τ => (E0t p.1 τ) ^ (-(3 / 4 : ℝ))) :=
    (JointC.comp_fixed hR_lt he_lt (contDiffOn_rpow_const_pos he_lo_pos 8)
      (hE0t_J.of_le (by omega)) hE0t_maps).lift_fst
  have hv_J : JointC KP (-R) R 8 (fun p τ => (τ ^ 2 - p.2) / Real.sqrt (E0t p.1 τ)) := by
    have hτ2 : JointC KP (-R) R 8 (fun _ τ => τ ^ 2) := by
      simpa only [sq] using (JointC.id hR_lt 8).mul hR_lt (JointC.id hR_lt 8)
    have hαc : JointC KP (-R) R 8 (fun p _ => p.2) := JointC.const hR_lt 8 continuousOn_snd
    refine ((hτ2.sub hR_lt hαc).mul hR_lt hE0t_p12).congr (fun p hp τ hτ => ?_)
    have hpos : 0 < E0t p.1 τ := lt_of_lt_of_le he_lo_pos (hE0t_maps p.1 hp.1 τ hτ).1
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  set Kf : Par → ℝ → ℝ → ℝ := fun μ α τ =>
    derivWithin (x_of_t μ) (Icc (-R) R) τ * (E0t μ τ) ^ (-(1 / 4 : ℝ)) *
      pcA ((τ ^ 2 - α) / Real.sqrt (E0t μ τ))
  set Kα : Par → ℝ → ℝ → ℝ := fun μ α τ =>
    -(derivWithin (x_of_t μ) (Icc (-R) R) τ * (E0t μ τ) ^ (-(3 / 4 : ℝ)) *
      pcA' ((τ ^ 2 - α) / Real.sqrt (E0t μ τ)))
  have hKf_J : JointC KP (-R) R 8 (fun p τ => Kf p.1 p.2 τ) :=
    (hx'_J.mul hR_lt hE0t_p14).mul hR_lt
      (JointC.comp_fixed hR_lt hv_lt (hpcA_cd9.of_le (by norm_num)) hv_J
        (fun p hp τ hτ => hv_maps p.1 hp.1 p.2 hp.2 τ hτ))
  have hKα_J : JointC KP (-R) R 8 (fun p τ => Kα p.1 p.2 τ) :=
    ((hx'_J.mul hR_lt hE0t_p34).mul hR_lt
      (JointC.comp_fixed hR_lt hv_lt hpcA'_cd8 hv_J
        (fun p hp τ hτ => hv_maps p.1 hp.1 p.2 hp.2 τ hτ))).neg hR_lt
  have hKf_pos : ∀ q ∈ KP ×ˢ Icc (-R) R, 0 < Kf q.1.1 q.1.2 q.2 := by
    rintro ⟨⟨μ, α⟩, τ⟩ ⟨⟨hμ, hα⟩, hτ⟩
    have h1 : 0 < derivWithin (x_of_t μ) (Icc (-R) R) τ := hx'_pos μ hμ τ hτ
    have h2 : 0 < (E0t μ τ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le he_lo_pos (hE0t_maps μ hμ τ hτ).1) _
    have h3 : 0 < pcA ((τ ^ 2 - α) / Real.sqrt (E0t μ τ)) :=
      pcA_pos (lt_of_lt_of_le (by norm_num : (-4 : ℝ) < v_lo) (hv_maps μ hμ α hα τ hτ).1)
    dsimp only [Kf]; positivity
  obtain ⟨qK, hqK_mem, hqK_min⟩ :=
    ((hK.prod isCompact_Icc).prod isCompact_Icc).exists_isMinOn
      ((hKne.prod ⟨0, by constructor <;> linarith⟩).prod ⟨0, by constructor <;> linarith⟩) hKf_J.continuousOn
  set k_lo := Kf qK.1.1 qK.1.2 qK.2
  have hk_lo_pos : 0 < k_lo := hKf_pos qK hqK_mem
  have hKf_lb : ∀ μ ∈ K, ∀ α ∈ Icc (-δ_K) δ_K, ∀ τ ∈ Icc (-R) R, k_lo ≤ Kf μ α τ :=
    fun μ hμ α hα τ hτ => isMinOn_iff.mp hqK_min ((μ, α), τ) ⟨⟨hμ, hα⟩, hτ⟩
  have hKf_dα : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, ∀ α ∈ Icc (-δ_K) δ_K,
      HasDerivWithinAt (fun α' => Kf μ α' τ) (Kα μ α τ) (Icc (-δ_K) δ_K) α := by
    intro μ hμ τ hτ α hα
    have hEpos : 0 < E0t μ τ := lt_of_lt_of_le he_lo_pos (hE0t_maps μ hμ τ hτ).1
    have harg : HasDerivWithinAt (fun α' => (τ ^ 2 - α') / Real.sqrt (E0t μ τ))
        (-(1 / Real.sqrt (E0t μ τ))) (Icc (-δ_K) δ_K) α := by
      have h1 := ((hasDerivWithinAt_id α (Icc (-δ_K) δ_K)).const_sub (τ ^ 2)).div_const (Real.sqrt (E0t μ τ))
      refine h1.congr_deriv ?_; ring
    have hpcA_d : HasDerivWithinAt pcA (pcA' ((τ ^ 2 - α) / Real.sqrt (E0t μ τ)))
        (Icc v_lo v_hi) ((τ ^ 2 - α) / Real.sqrt (E0t μ τ)) :=
      ((hpcA_cd9.of_le (by norm_num)).differentiableOn one_ne_zero _ (hv_maps μ hμ α hα τ hτ)).hasDerivWithinAt
    have hcomp := (hpcA_d.comp α harg (fun α' hα' => hv_maps μ hμ α' hα' τ hτ)).const_mul
      (derivWithin (x_of_t μ) (Icc (-R) R) τ * (E0t μ τ) ^ (-(1 / 4 : ℝ)))
    refine hcomp.congr_deriv ?_
    dsimp only [Kα]
    have hpow : (E0t μ τ) ^ (-(1 / 4 : ℝ)) * (Real.sqrt (E0t μ τ))⁻¹ = (E0t μ τ) ^ (-(3 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hEpos.le, ← Real.rpow_add hEpos]
      congr 1; norm_num
    calc derivWithin (x_of_t μ) (Icc (-R) R) τ * (E0t μ τ) ^ (-(1 / 4 : ℝ)) *
          (pcA' ((τ ^ 2 - α) / Real.sqrt (E0t μ τ)) * -(1 / Real.sqrt (E0t μ τ)))
        = -(derivWithin (x_of_t μ) (Icc (-R) R) τ *
          ((E0t μ τ) ^ (-(1 / 4 : ℝ)) * (Real.sqrt (E0t μ τ))⁻¹) *
          pcA' ((τ ^ 2 - α) / Real.sqrt (E0t μ τ))) := by ring
      _ = -(derivWithin (x_of_t μ) (Icc (-R) R) τ * (E0t μ τ) ^ (-(3 / 4 : ℝ)) *
          pcA' ((τ ^ 2 - α) / Real.sqrt (E0t μ τ))) := by rw [hpow]
  have hdisp : ∀ μ ∈ K, ∀ α ∈ Icc (-δ_K) δ_K, ∀ τ ∈ Icc (-R) R,
      let u := uc μ + x_of_t μ τ
      let X := F.bandHi μ - α
      let Υ := (X - F.B 0 μ u) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) u))
      (α ≤ τ ^ 2 → Real.sqrt (τ ^ 2 - α) * Kf μ α τ =
        arccoshR Υ * derivWithin (x_of_t μ) (Icc (-R) R) τ ∧ 1 ≤ Υ) ∧
      (τ ^ 2 ≤ α → Real.sqrt (α - τ ^ 2) * Kf μ α τ =
        Real.arccos Υ * derivWithin (x_of_t μ) (Icc (-R) R) τ ∧ -1 < Υ ∧ Υ ≤ 1) := by
    intro μ hμ α hα τ hτ
    dsimp only
    set u := uc μ + x_of_t μ τ
    set v := (τ ^ 2 - α) / Real.sqrt (E0t μ τ)
    have hEpos : 0 < E0t μ τ := lt_of_lt_of_le he_lo_pos (hE0t_maps μ hμ τ hτ).1
    have hsqE : 0 < Real.sqrt (E0t μ τ) := Real.sqrt_pos.mpr hEpos
    have hΥ : (F.bandHi μ - α - F.B 0 μ u) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) u)) = 1 + v / 2 := by
      have hsq := ht_sq μ hμ (x_of_t μ τ) ⟨(hx_mem μ hμ τ hτ).1.le, (hx_mem μ hμ τ hτ).2.le⟩
      rw [htx_eq μ hμ τ hτ] at hsq
      have hf : fPlus F.L (F.G 0 μ) (F.B 0 μ) u = F.B 0 μ u + 2 * Real.sqrt (E0t μ τ) := rfl
      have hnum : F.bandHi μ - α - F.B 0 μ u = 2 * Real.sqrt (E0t μ τ) + (τ ^ 2 - α) := by linarith
      change (F.bandHi μ - α - F.B 0 μ u) / (2 * Real.sqrt (E0t μ τ)) = 1 + v / 2
      rw [hnum]; dsimp only [v]; field_simp
    have hpow4 : Real.sqrt (Real.sqrt (E0t μ τ))⁻¹ = (E0t μ τ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg hEpos.le, ← Real.rpow_mul hEpos.le]
      congr 1; norm_num
    rw [hΥ]
    constructor
    · intro hle
      have hv_nn : 0 ≤ v := div_nonneg (sub_nonneg.mpr hle) hsqE.le
      refine ⟨?_, by linarith⟩
      rw [← sqrt_mul_pcA_eq_arccoshR hv_nn]
      have hsqv : Real.sqrt v = Real.sqrt (τ ^ 2 - α) * (E0t μ τ) ^ (-(1 / 4 : ℝ)) := by
        dsimp only [v]; rw [div_eq_mul_inv, Real.sqrt_mul (sub_nonneg.mpr hle), hpow4]
      rw [hsqv]; dsimp only [Kf]; ring
    · intro hle
      have hv_np : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hsqE.le
      have hv_lo' : -4 < v := lt_of_lt_of_le (by norm_num : (-4 : ℝ) < v_lo) (hv_maps μ hμ α hα τ hτ).1
      refine ⟨?_, by linarith, by linarith⟩
      rw [← sqrt_neg_mul_pcA_eq_arccos hv_lo' hv_np]
      have hsqv : Real.sqrt (-v) = Real.sqrt (α - τ ^ 2) * (E0t μ τ) ^ (-(1 / 4 : ℝ)) := by
        have hnv : -v = (α - τ ^ 2) * (Real.sqrt (E0t μ τ))⁻¹ := by dsimp only [v]; ring
        rw [hnv, Real.sqrt_mul (sub_nonneg.mpr hle), hpow4]
      rw [hsqv]; dsimp only [Kf]; ring
  have hKf0_dα : ∀ μ ∈ K, ∀ j < 8, ∀ α ∈ Icc (-δ_K) δ_K,
      HasDerivWithinAt (fun β => iteratedDerivWithin j (Kf μ β) (Icc (-R) R) 0)
        (iteratedDerivWithin j (Kα μ α) (Icc (-R) R) 0) (Icc (-δ_K) δ_K) α := by
    intro μ hμ j hj α hα
    have hG_J : JointC (Icc (-δ_K) δ_K) (-R) R 8 (fun β τ => Kα μ β τ) :=
      hKα_J.fix_fst hμ
    exact hasDerivWithinAt_iteratedDerivWithin_param hδ_K_pos hR_pos
      (fun β hβ => hKf_J.1 (μ, β) ⟨hμ, hβ⟩) hG_J
      (fun β hβ τ hτ => hKf_dα μ hμ τ hτ β hβ) hj.le ⟨by linarith, by linarith⟩ hα
  exact ⟨r_u, R, δ_K, k_lo, c_t, e_lo, t, x_of_t, Kf, Kα,
    hr_u_pos, hr_u_le, hR_pos, hδ_K_pos, hk_lo_pos, hc_t_pos, he_lo_pos,
    hE0_lb, ht_J, ht_zero, ht'_lb, ht_sq, hx_J, hx_zero,
    fun μ hμ τ hτ => ⟨hx_mem μ hμ τ hτ, htx_eq μ hμ τ hτ⟩, hx'_pos,
    hKf_J, hKα_J, hKf_lb, hKf_dα, hKf0_dα, hdisp, fun _ _ _ _ _ _ => rfl⟩

/-- `C^n` inversion of `modelOutAct z_lo m` for any `1 ≤ n`, `|m| ≤ m_hi`, `4 m_hi ≤ z_lo^2 / 2`,
on `A ∈ [0, A_hi]`. -/
theorem exists_modelOutInv_Cn {z_lo m_hi A_hi : ℝ} (hz_lo : 0 < z_lo) (hm_hi : 0 ≤ m_hi)
    (hA_hi : 0 < A_hi) (h4m : 4 * m_hi ≤ z_lo ^ 2 / 2) {n : ℕ} (hn1 : 1 ≤ n) :
    ∃ (z_hi : ℝ) (inv : ℝ → ℝ → ℝ),
      z_lo < z_hi ∧
      JointC (Icc (-m_hi) m_hi) 0 A_hi n inv ∧
      (∀ m ∈ Icc (-m_hi) m_hi, ∀ A ∈ Icc 0 A_hi,
        inv m A ∈ Icc z_lo z_hi ∧ modelOutAct z_lo m (inv m A) = A) ∧
      (∀ m ∈ Icc (-m_hi) m_hi, ∀ z ∈ Icc z_lo z_hi,
        modelOutAct z_lo m z ∈ Icc 0 A_hi → inv m (modelOutAct z_lo m z) = z) ∧
      (∀ m ∈ Icc (-m_hi) m_hi, ∀ A ∈ Icc 0 A_hi,
        derivWithin (inv m) (Icc 0 A_hi) A = 2 / Real.sqrt (inv m A ^ 2 - 4 * m)) := by
  set z_lo0 : ℝ := 3 * z_lo / 4
  have hz_lo0_lt : z_lo0 < z_lo := by dsimp only [z_lo0]; linarith
  have hz_lo0_pos : 0 < z_lo0 := by dsimp only [z_lo0]; linarith
  have harg_lb : ∀ m ∈ Icc (-m_hi) m_hi, ∀ ξ, z_lo0 ≤ ξ → z_lo ^ 2 / 16 ≤ ξ ^ 2 - 4 * m := by
    intro m hm ξ hξ
    have h1 : z_lo0 ^ 2 ≤ ξ ^ 2 := by nlinarith [hz_lo0_pos, hξ]
    have h2 : z_lo0 ^ 2 = 9 * z_lo ^ 2 / 16 := by dsimp only [z_lo0]; ring
    nlinarith [hm.2, h4m]
  set c_out : ℝ := z_lo / 8
  have hc_out_pos : 0 < c_out := by positivity
  have hint_lb : ∀ m ∈ Icc (-m_hi) m_hi, ∀ ξ, z_lo0 ≤ ξ →
      c_out ≤ (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m) := by
    intro m hm ξ hξ
    have h1 : Real.sqrt (z_lo ^ 2 / 16) ≤ Real.sqrt (ξ ^ 2 - 4 * m) := Real.sqrt_le_sqrt (harg_lb m hm ξ hξ)
    have h2 : Real.sqrt (z_lo ^ 2 / 16) = z_lo / 4 := by
      rw [show z_lo ^ 2 / 16 = (z_lo / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    dsimp only [c_out]; linarith
  set z_hi : ℝ := z_lo + A_hi / c_out + 1
  have hz_lt : z_lo0 < z_hi := by dsimp only [z_hi]; linarith [div_pos hA_hi hc_out_pos]
  have hz_lo_hi : z_lo < z_hi := by dsimp only [z_hi]; linarith [div_pos hA_hi hc_out_pos]
  have harg_J : JointC (Icc (-m_hi) m_hi) z_lo0 z_hi n (fun m ξ => ξ ^ 2 - 4 * m) := by
    have hξ2 : JointC (Icc (-m_hi) m_hi) z_lo0 z_hi n (fun _ ξ => ξ ^ 2) := by
      simpa only [sq] using (JointC.id hz_lt n).mul hz_lt (JointC.id hz_lt n)
    have h4mc : JointC (Icc (-m_hi) m_hi) z_lo0 z_hi n (fun m _ => 4 * m) :=
      JointC.const hz_lt n (continuousOn_const.mul continuousOn_id)
    exact hξ2.sub hz_lt h4mc
  set w_lo := z_lo ^ 2 / 16
  set w_hi := z_hi ^ 2 + 4 * m_hi + 1
  have hw_lo_pos : 0 < w_lo := by positivity
  have hw_lt : w_lo < w_hi := by dsimp only [w_lo, w_hi]; nlinarith
  have hintegrand_J : JointC (Icc (-m_hi) m_hi) z_lo0 z_hi n
      (fun m ξ => (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m)) := by
    have hsq := JointC.comp_fixed hz_lt hw_lt (contDiffOn_sqrt_pos hw_lo_pos n) harg_J
      (fun m hm ξ hξ => ⟨harg_lb m hm ξ hξ.1, by dsimp only [w_hi]; nlinarith [hm.1, hξ.1, hξ.2, hz_lo0_pos]⟩)
    exact (JointC.const hz_lt n (continuousOn_const (c := (1 / 2 : ℝ)))).mul hz_lt hsq
  have hF_d : ∀ m ∈ Icc (-m_hi) m_hi, ∀ z ∈ Icc z_lo0 z_hi,
      HasDerivWithinAt (modelOutAct z_lo m) ((1 / 2 : ℝ) * Real.sqrt (z ^ 2 - 4 * m)) (Icc z_lo0 z_hi) z :=
    fun m hm z hz => hasDerivWithinAt_integral_right_Icc ⟨hz_lo0_lt.le, hz_lo_hi.le⟩
      (hintegrand_J.1 m hm).continuousOn hz
  have hF_deriv_eq : ∀ m ∈ Icc (-m_hi) m_hi, ∀ z ∈ Icc z_lo0 z_hi,
      derivWithin (modelOutAct z_lo m) (Icc z_lo0 z_hi) z = (1 / 2 : ℝ) * Real.sqrt (z ^ 2 - 4 * m) :=
    fun m hm z hz => (hF_d m hm z hz).derivWithin (uniqueDiffOn_Icc hz_lt z hz)
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ => modelOutAct z_lo p.1 p.2) (Icc (-m_hi) m_hi ×ˢ Icc z_lo0 z_hi) := by
    have hrew : ∀ p ∈ Icc (-m_hi) m_hi ×ˢ Icc z_lo0 z_hi,
        modelOutAct z_lo p.1 p.2 =
          (p.2 - z_lo) * ∫ s in (0 : ℝ)..1, (1 / 2 : ℝ) * Real.sqrt ((z_lo + s * (p.2 - z_lo)) ^ 2 - 4 * p.1) := by
      rintro ⟨m, z⟩ ⟨_, _⟩
      unfold modelOutAct
      by_cases hzz : z = z_lo
      · simp [hzz]
      · have hne : z - z_lo ≠ 0 := sub_ne_zero.mpr hzz
        have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
          (f := fun ξ => (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m)) hne z_lo
        simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub
        have hmul := congrArg ((z - z_lo) * ·) hsub
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
        dsimp only; rw [← hmul]
        congr 1; refine intervalIntegral.integral_congr (fun s _ => ?_); ring_nf
    refine (ContinuousOn.mul (continuousOn_snd.sub continuousOn_const)
      (continuousOn_integral_unit_param (S := Icc (-m_hi) m_hi ×ˢ Icc z_lo0 z_hi)
        (G := fun p s => (1 / 2 : ℝ) * Real.sqrt ((z_lo + s * (p.2 - z_lo)) ^ 2 - 4 * p.1)) ?_)).congr hrew
    fun_prop
  have hF_J : JointC (Icc (-m_hi) m_hi) z_lo0 z_hi n (modelOutAct z_lo) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hcd : ∀ k ∈ Icc (-m_hi) m_hi, ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (modelOutAct z_lo k) (Icc z_lo0 z_hi) := by
      intro k hk
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hz_lt)]
      refine ⟨fun z hz => (hF_d k hk z hz).differentiableWithinAt, fun h => by norm_num at h, ?_⟩
      exact ((hintegrand_J.1 k hk).of_le (by exact_mod_cast Nat.le_succ m)).congr (hF_deriv_eq k hk)
    exact JointC.of_deriv hcd hF_cont ((hintegrand_J.of_le (Nat.le_succ m)).congr hF_deriv_eq)
  have hF_diff : ∀ m ∈ Icc (-m_hi) m_hi, ∀ z₁ ∈ Icc z_lo0 z_hi, ∀ z₂ ∈ Icc z_lo0 z_hi, z₁ ≤ z₂ →
      c_out * (z₂ - z₁) ≤ modelOutAct z_lo m z₂ - modelOutAct z_lo m z₁ := by
    intro m hm z₁ hz₁ z₂ hz₂ hle
    rcases hle.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (modelOutAct z_lo m)
      (fun y => (1 / 2 : ℝ) * Real.sqrt (y ^ 2 - 4 * m)) hlt
      ((hF_J.1 m hm).continuousOn.mono (Icc_subset_Icc hz₁.1 hz₂.2))
      (fun y hy => (hF_d m hm y ⟨(lt_of_le_of_lt hz₁.1 hy.1).le, (lt_of_lt_of_le hy.2 hz₂.2).le⟩).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hz₁.1 hy.1) (lt_of_lt_of_le hy.2 hz₂.2)))
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
    have hlb := hint_lb m hm ξ (lt_of_le_of_lt hz₁.1 hξ.1).le
    nlinarith
  have hF_surj : ∀ m ∈ Icc (-m_hi) m_hi, ∀ A ∈ Icc 0 A_hi, ∃ z ∈ Icc z_lo z_hi,
      z ∈ Ioo z_lo0 z_hi ∧ modelOutAct z_lo m z = A := by
    intro m hm A hA
    have h0 : modelOutAct z_lo m z_lo = 0 := by simp [modelOutAct]
    have hhi : A_hi < modelOutAct z_lo m z_hi := by
      have h1 := hF_diff m hm z_lo ⟨hz_lo0_lt.le, hz_lo_hi.le⟩ z_hi (right_mem_Icc.mpr hz_lt.le) hz_lo_hi.le
      rw [h0, sub_zero] at h1
      have h2 : z_hi - z_lo = A_hi / c_out + 1 := by dsimp only [z_hi]; ring
      rw [h2, mul_add, mul_div_cancel₀ _ hc_out_pos.ne', mul_one] at h1
      linarith
    have hA_in : A ∈ Icc (modelOutAct z_lo m z_lo) (modelOutAct z_lo m z_hi) :=
      ⟨by linarith [hA.1, h0], by linarith [hA.2, hhi]⟩
    obtain ⟨z, hz_mem, hFz⟩ := intermediate_value_Icc hz_lo_hi.le
      ((hF_J.1 m hm).continuousOn.mono (Icc_subset_Icc hz_lo0_lt.le le_rfl)) hA_in
    refine ⟨z, hz_mem, ⟨lt_of_lt_of_le hz_lo0_lt hz_mem.1,
      lt_of_le_of_ne hz_mem.2 (fun h => by rw [h] at hFz; linarith [hA.2, hhi])⟩, hFz⟩
  have hF_surj' : ∀ m A, ∃ z : ℝ, (m ∈ Icc (-m_hi) m_hi ∧ A ∈ Icc 0 A_hi) →
      z ∈ Icc z_lo z_hi ∧ z ∈ Ioo z_lo0 z_hi ∧ modelOutAct z_lo m z = A := by
    intro m A
    by_cases h : m ∈ Icc (-m_hi) m_hi ∧ A ∈ Icc 0 A_hi
    · obtain ⟨z, hz1, hz2, hz3⟩ := hF_surj m h.1 A h.2
      exact ⟨z, fun _ => ⟨hz1, hz2, hz3⟩⟩
    · exact ⟨z_lo, fun h' => absurd h' h⟩
  choose inv hinv_sp using hF_surj'
  have hinv_spec : ∀ m ∈ Icc (-m_hi) m_hi, ∀ A ∈ Icc 0 A_hi,
      inv m A ∈ Icc z_lo z_hi ∧ inv m A ∈ Ioo z_lo0 z_hi ∧ modelOutAct z_lo m (inv m A) = A :=
    fun m hm A hA => hinv_sp m A ⟨hm, hA⟩
  have hinv_cont : ContinuousOn (fun p : ℝ × ℝ => inv p.1 p.2) (Icc (-m_hi) m_hi ×ˢ Icc 0 A_hi) := by
    intro ⟨m0, A0⟩ ⟨hm0, hA0⟩
    show Tendsto (fun p : ℝ × ℝ => inv p.1 p.2) (𝓝[Icc (-m_hi) m_hi ×ˢ Icc 0 A_hi] (m0, A0)) (𝓝 (inv m0 A0))
    rw [Metric.tendsto_nhds]
    intro ε hε
    set z0 := inv m0 A0
    have hz0_mem : z0 ∈ Icc z_lo0 z_hi := ⟨(hinv_spec m0 hm0 A0 hA0).2.1.1.le, (hinv_spec m0 hm0 A0 hA0).2.1.2.le⟩
    have hFc : ContinuousWithinAt (fun m => modelOutAct z_lo m z0) (Icc (-m_hi) m_hi) m0 :=
      (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun m hm => ⟨hm, hz0_mem⟩)) m0 hm0
    have hev_m : ∀ᶠ m in 𝓝[Icc (-m_hi) m_hi] m0, |modelOutAct z_lo m z0 - modelOutAct z_lo m0 z0| < c_out * ε / 2 :=
      Metric.tendsto_nhds.mp hFc (c_out * ε / 2) (by positivity)
    have hev_A : ∀ᶠ A in 𝓝[Icc 0 A_hi] A0, |A - A0| < c_out * ε / 2 :=
      Metric.tendsto_nhds.mp continuousWithinAt_id (c_out * ε / 2) (by positivity)
    have hprod : ∀ᶠ p : ℝ × ℝ in 𝓝[Icc (-m_hi) m_hi ×ˢ Icc 0 A_hi] (m0, A0),
        |modelOutAct z_lo p.1 z0 - modelOutAct z_lo m0 z0| < c_out * ε / 2 ∧ |p.2 - A0| < c_out * ε / 2 := by
      rw [nhdsWithin_prod_eq]; exact hev_m.prod_mk hev_A
    filter_upwards [hprod, self_mem_nhdsWithin] with ⟨m, A⟩ ⟨h1, h2⟩ ⟨hm, hA⟩
    have hzm : inv m A ∈ Icc z_lo0 z_hi := ⟨(hinv_spec m hm A hA).2.1.1.le, (hinv_spec m hm A hA).2.1.2.le⟩
    have hdiff : c_out * |inv m A - z0| ≤ |modelOutAct z_lo m (inv m A) - modelOutAct z_lo m z0| := by
      rcases le_total (inv m A) z0 with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        rw [abs_sub_comm]; exact (hF_diff m hm (inv m A) hzm z0 hz0_mem hle).trans (le_abs_self _)
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact (hF_diff m hm z0 hz0_mem (inv m A) hzm hle).trans (le_abs_self _)
    have htri : |modelOutAct z_lo m (inv m A) - modelOutAct z_lo m z0| < c_out * ε := by
      rw [(hinv_spec m hm A hA).2.2]
      have h0 : modelOutAct z_lo m0 z0 = A0 := (hinv_spec m0 hm0 A0 hA0).2.2
      rw [h0] at h1
      have := abs_add_le (A - A0) (A0 - modelOutAct z_lo m z0)
      rw [show A - A0 + (A0 - modelOutAct z_lo m z0) = A - modelOutAct z_lo m z0 by ring,
        abs_sub_comm A0] at this
      linarith
    rw [Real.dist_eq]; nlinarith
  obtain ⟨hinv_J, hinv_d⟩ := JointC.inv1D hz_lt hA_hi hn1 hF_J
    (fun m hm z hz => by rw [hF_deriv_eq m hm z hz]; exact lt_of_lt_of_le hc_out_pos (hint_lb m hm z hz.1))
    (fun m hm A hA => (hinv_spec m hm A hA).2.1)
    (fun m hm A hA => (hinv_spec m hm A hA).2.2) hinv_cont
  refine ⟨z_hi, inv, hz_lo_hi, hinv_J, fun m hm A hA => ⟨(hinv_spec m hm A hA).1, (hinv_spec m hm A hA).2.2⟩,
    ?_, ?_⟩
  · intro m hm z hz hFz
    have h1 := hinv_spec m hm (modelOutAct z_lo m z) hFz
    have hzm : z ∈ Icc z_lo0 z_hi := ⟨hz_lo0_lt.le.trans hz.1, hz.2⟩
    have hzm2 : inv m (modelOutAct z_lo m z) ∈ Icc z_lo0 z_hi := ⟨h1.2.1.1.le, h1.2.1.2.le⟩
    rcases le_total (inv m (modelOutAct z_lo m z)) z with hle | hle
    · have h := hF_diff m hm _ hzm2 z hzm hle; rw [h1.2.2, sub_self] at h; nlinarith
    · have h := hF_diff m hm z hzm _ hzm2 hle; rw [h1.2.2, sub_self] at h; nlinarith
  · intro m hm A hA
    rw [hinv_d m hm A hA, hF_deriv_eq m hm (inv m A) ⟨(hinv_spec m hm A hA).2.1.1.le, (hinv_spec m hm A hA).2.1.2.le⟩]
    ring

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_morse_pc_data_C8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_morse_pc_data_C8

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_modelOutInv_Cn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_modelOutInv_Cn

end FormalResearch.JacobiEigenvectors.Charts
