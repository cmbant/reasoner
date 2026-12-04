module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOv
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNode

/-!
# FIVE-U assembly A4: the pointwise Mid cell floor on the closed Voronoi cell

`mid_pt_all`: `mid_pt_ov` also at the node `v = |a_n|`, by `mid_node` (continuity from the right, the right half of the cell is
nondegenerate).  Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAll

open FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm UpperA4MidGeom
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE8 FormalResearch.ModularBootstrap.FiveTerm.UpperA4Wpt
  FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCore FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOv
  FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNode

set_option maxHeartbeats 1600000 in
theorem mid_pt_all_genU {C0 C1 Cs CT Ca K a0 : ℝ} {na : ℕ} (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1)
    (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca) (hK : 0 ≤ K) :
    ∃ n1 A B B0 Ea : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ B0 ∧ 0 ≤ Ea ∧
      ∀ (P : UpperParams) (c Cθ : ℝ) (t t1 t2 t3 w w1 w2 : ℝ → ℝ) (n : ℕ) (d v : ℝ) (ew : ℕ → ℝ) (η cm : ℝ) (us es : ℕ → ℝ) (dchi x1 : ℝ),
        Upper.Window.AiryProdTailHypothesis 1 us es →
        (∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c → us k = airyZero k) →
        (∀ k : ℕ, 2 * Nsplit P.toCutoffParams c < k → es k = 0) →
        0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c → 3 * a0 ≤ (P.n0 : ℝ) →
        ScaleHyp t t1 t2 t3 C0 →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → t k = -us k) →
        WeightHyp w w1 w2 C0 →
        (∀ k : ℕ, P.n0 < k → n - n / 3 ≤ k → k ≤ Nsplit P.toCutoffParams c →
          w (k : ℝ) = ew k ^ 2) →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < k → 2 * k ≤ 3 * Nsplit P.toCutoffParams c →
          |w (k : ℝ) - ew k ^ 2| ≤
            Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * t1 (k : ℝ) ^ 2) →
        ew n = t1 (n : ℝ) / dchi * (η * x1) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → ew k ^ 2 ≤ es k ^ 2) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - us k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        (∀ m : ℕ, 3 ≤ m → m + 1 ≤ 2 * Nsplit P.toCutoffParams c → 8 / 3 * C0 * Real.exp C0 ≤ (m : ℝ) ^ 2 →
          |t1 (m : ℝ) - kappaComb * airySite1 m| ≤
            (24 * Cs / kappaComb * lam c * (m : ℝ) ^ (-(1 / 3) : ℝ) + 2 * C0 * Real.exp C0 / (m : ℝ) ^ 2) *
              (kappaComb * airySite1 m)) →
        (∀ k : ℕ, ew k ^ 2 ≤ Cs * lam c) →
        5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
            (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * (Cs * lam c) ^ 2 ≤
          K * (c⁻¹ * Real.log c) →
        K * (c⁻¹ * Real.log c) ≤ 1 →
        (∀ m : ℕ, na ≤ m → |1 / airyAi' (airyZero m) ^ 2 - kappaComb * airySite1 m| ≤
          Ca * (m : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 m)) →
        n1 ≤ (n : ℝ) → n ≤ Nsplit P.toCutoffParams c → P.n0 < n →
        0 < cm → 0 ≤ η → cm = 2 * Real.sinh (π * η) ^ 2 → η < 1 / 4 →
        η ^ 2 ≤ C1 * lam c * (n : ℝ) ^ (2 / 3 : ℝ) →
        0 < x1 →
        |dchi / x1 - 1| ≤
          CT * (n : ℝ) ^ (-2 : ℝ) →
        A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) ≤ 1 / 2 →
        AiryCell n v → 0 ≤ v - |airyZero 1| - d →
        (1 - (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)))) *
          (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
            1 / 2 * AbaseWtip d v * cm) ≤
        (Upper.Window.airyWindowProd 1 (airyZero 1 - d) us es ((-v : ℝ) : ℂ)).re := by
  obtain ⟨n1o, A, B, B0, Ea, hA, hB, hB0, hEa, hov⟩ := mid_pt_ov_genU (C0 := C0) (C1 := C1) (Cs := Cs)
    (CT := CT) (Ca := Ca) (K := K) (a0 := a0) (na := na) hC0 ha0 hC1 hCs hCT hCa hK
  refine ⟨max n1o 2, A, B, B0, Ea, hA, hB, hB0, hEa, ?_⟩
  intro P c Cθ t t1 t2 t3 w w1 w2 n d v ew η cm us es dchi x1 hH hu0 he0 hCθ hν hc h3a hS hnode hW hwex hwbr hxd hesm hdisp ht1 hAe hS5 hS1 hinv hn hnN hnn0
    hcosh hη0 hcmη hη4 hη2 hxj hq hΛ hcell hpref
  have hn1 : n1o ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn2r : (2 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := by exact_mod_cast hn2r
  by_cases hv : v = |airyZero n|
  · subst hv
    have hz1 : |airyZero 1| < |airyZero n| := abs_airy_lt le_rfl (by omega)
    have hgap : |airyZero n| < |airyZero (n + 1)| := abs_airy_lt (by omega) (by omega)
    have hg : 0 < (|airyZero (n + 1)| - |airyZero n|) / 2 := by linarith only [hgap]
    have hlow : |airyZero (n - 1)| < |airyZero n| := abs_airy_lt (by omega) (by omega)
    obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 = A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
        B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
          ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
        B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := ⟨_, rfl⟩
    have key := mid_node_gen (fun v => (Upper.Window.airyWindowProd 1 (airyZero 1 - d) us es ((-v : ℝ) : ℂ)).re) (FormalResearch.ModularBootstrap.FiveTerm.UpperA4Low.wtip_re_continuous_gen hH d) d E0 Ea ((n : ℝ) ^ (-(2 / 3) : ℝ)) (cm) hz1 hg (by
      intro u hu1 hu2
      have hcu : AiryCell n u := by
        constructor
        · linarith only [hlow, hu1]
        · linarith only [hu2]
      have hmain := hov P c Cθ t t1 t2 t3 w w1 w2 n d u ew η cm us es dchi x1 hH hu0 he0 hCθ hν hc h3a hS hnode hW hwex hwbr hxd hesm hdisp ht1 hAe hS5 hS1
        hinv hn1 hnN hnn0 hcosh hη0 hcmη hη4 hη2 hxj hq hΛ hcu (ne_of_gt hu1) (by linarith only [hpref, hu1])
      have e : E0 + Ea * (abs (u - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) =
          A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Ea * (abs (u - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := by rw [hE0]; ring
      rw [e]; exact hmain)
    have e : E0 + Ea * (abs (|airyZero n| - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) =
          A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Ea * (abs (|airyZero n| - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := by rw [hE0]; ring
    rw [e] at key; exact key
  · exact hov P c Cθ t t1 t2 t3 w w1 w2 n d v ew η cm us es dchi x1 hH hu0 he0 hCθ hν hc h3a hS hnode hW hwex hwbr hxd hesm hdisp ht1 hAe hS5 hS1
      hinv hn1 hnN hnn0 hcosh hη0 hcmη hη4 hη2 hxj hq hΛ hcell hv hpref




set_option maxHeartbeats 1600000 in
theorem mid_pt_all_gen {C0 C1 Cs CT Ca K a0 : ℝ} {na : ℕ} (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1)
    (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca) (hK : 0 ≤ K) :
    ∃ n1 A B B0 Ea : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ B0 ∧ 0 ≤ Ea ∧
      ∀ (P : UpperParams) (c Cθ : ℝ) (t t1 t2 t3 w w1 w2 : ℝ → ℝ) (n : ℕ) (d v : ℝ) (ew : ℕ → ℝ) (η cm : ℝ),
        0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c → 3 * a0 ≤ (P.n0 : ℝ) →
        ScaleHyp t t1 t2 t3 C0 →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → t k = -uSite P.toCutoffParams c k) →
        WeightHyp w w1 w2 C0 →
        (∀ k : ℕ, P.n0 < k → n - n / 3 ≤ k → k ≤ Nsplit P.toCutoffParams c →
          w (k : ℝ) = ew k ^ 2) →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < k → 2 * k ≤ 3 * Nsplit P.toCutoffParams c →
          |w (k : ℝ) - ew k ^ 2| ≤
            Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * t1 (k : ℝ) ^ 2) →
        ew n = t1 (n : ℝ) / deriv (chiTilde P.toCutoffParams c) (n : ℝ) * (η * xj1 P.toCutoffParams c (n : ℝ)) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → ew k ^ 2 ≤ epsU P c k ^ 2) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        (∀ k : ℕ, ew k ^ 2 ≤ Cs * lam c) →
        5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
            (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * (Cs * lam c) ^ 2 ≤
          K * (c⁻¹ * Real.log c) →
        K * (c⁻¹ * Real.log c) ≤ 1 →
        (∀ m : ℕ, na ≤ m → |1 / airyAi' (airyZero m) ^ 2 - kappaComb * airySite1 m| ≤
          Ca * (m : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 m)) →
        n1 ≤ (n : ℝ) → n ≤ Nsplit P.toCutoffParams c → P.n0 < n →
        0 < cm → 0 ≤ η → cm = 2 * Real.sinh (π * η) ^ 2 → η < 1 / 4 →
        η ^ 2 ≤ C1 * lam c * (n : ℝ) ^ (2 / 3 : ℝ) →
        0 < xj1 P.toCutoffParams c n →
        |deriv (chiTilde P.toCutoffParams c) n / xj1 P.toCutoffParams c n - 1| ≤
          CT * (n : ℝ) ^ (-2 : ℝ) →
        A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) ≤ 1 / 2 →
        AiryCell n v → 0 ≤ v - |airyZero 1| - d →
        (1 - (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)))) *
          (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
            1 / 2 * AbaseWtip d v * cm) ≤
        (Wtip P c d ((-v : ℝ) : ℂ)).re := by
  obtain ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, h⟩ := mid_pt_all_genU (C0 := C0) (C1 := C1) (Cs := Cs) (CT := CT)
    (Ca := Ca) (K := K) (a0 := a0) (na := na) hC0 ha0 hC1 hCs hCT hCa hK
  refine ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, ?_⟩
  intro P c Cθ t t1 t2 t3 w w1 w2 n d v ew η cm hCθ hν hc h3a hS hnode hW hwex hwbr hxd hesm hdisp
  exact h P c Cθ t t1 t2 t3 w w1 w2 n d v ew η cm (uSite P.toCutoffParams c) (epsU P c)
    (deriv (chiTilde P.toCutoffParams c) (n : ℝ)) (xj1 P.toCutoffParams c (n : ℝ)) (UpperE8.wtip_tail_hyp P c)
    (fun k _ hk => by unfold uSite; exact ite_eq_left_iff.2 (fun h => absurd hk h))
    (fun k hk => by unfold epsU; rw [ite_eq_right_iff.2]; intro h; omega) hCθ hν hc h3a hS hnode hW hwex hwbr hxd hesm hdisp
    (fun m h3 h4 hA => UpperE8.t1_rel_airy hC0 hS P.toCutoffParams c hnode (Cd := Cs) (Λ := lam c) hdisp
      (n := m) h3 h4 hA)

set_option maxHeartbeats 1600000 in
theorem mid_pt_all {C0 C1 Cs CT Ca K a0 : ℝ} {na : ℕ} (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1)
    (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca) (hK : 0 ≤ K) :
    ∃ n1 A B B0 Ea : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ B0 ∧ 0 ≤ Ea ∧
      ∀ (P : UpperParams) (c Cθ : ℝ) (t t1 t2 t3 w w1 w2 : ℝ → ℝ) (n : ℕ) (d v : ℝ),
        0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c → 3 * a0 ≤ (P.n0 : ℝ) →
        ScaleHyp t t1 t2 t3 C0 →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → t k = -uSite P.toCutoffParams c k) →
        WeightHyp w w1 w2 C0 →
        (∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → k ≤ Nsplit P.toCutoffParams c →
          w (k : ℝ) = epsU P c k ^ 2) →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < k → 2 * k ≤ 3 * Nsplit P.toCutoffParams c →
          |w (k : ℝ) - epsU P c k ^ 2| ≤
            Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * t1 (k : ℝ) ^ 2) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
          epsU P c k = t1 (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ) *
            (eta P c k * xj1 P.toCutoffParams c (k : ℝ))) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        (∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) →
        5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
            (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * (Cs * lam c) ^ 2 ≤
          K * (c⁻¹ * Real.log c) →
        K * (c⁻¹ * Real.log c) ≤ 1 →
        (∀ m : ℕ, na ≤ m → |1 / airyAi' (airyZero m) ^ 2 - kappaComb * airySite1 m| ≤
          Ca * (m : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 m)) →
        n1 ≤ (n : ℝ) → n ≤ Nsplit P.toCutoffParams c → P.n0 < n →
        0 < coshm1 P c n → eta P c n < 1 / 4 →
        eta P c n ^ 2 ≤ C1 * lam c * (n : ℝ) ^ (2 / 3 : ℝ) →
        0 < xj1 P.toCutoffParams c n →
        |deriv (chiTilde P.toCutoffParams c) n / xj1 P.toCutoffParams c n - 1| ≤
          CT * (n : ℝ) ^ (-2 : ℝ) →
        A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) ≤ 1 / 2 →
        AiryCell n v → 0 ≤ v - |airyZero 1| - d →
        (1 - (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)))) *
          (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
            1 / 2 * AbaseWtip d v * coshm1 P c n) ≤
        (Wtip P c d ((-v : ℝ) : ℂ)).re := by
  obtain ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, h⟩ := mid_pt_all_gen (C0 := C0) (C1 := C1) (Cs := Cs) (CT := CT)
    (Ca := Ca) (K := K) (a0 := a0) (na := na) hC0 ha0 hC1 hCs hCT hCa hK
  refine ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, ?_⟩
  intro P c Cθ t t1 t2 t3 w w1 w2 n d v hCθ hν hc h3a hS hnode hW hwex hwbr hxd hdisp hAe hS5 hS1 hinv hn hnN
    hnn0 hcosh hη4 hη2 hxj hq hΛ hcell hpref
  have hn2 : 2 ≤ n := by have := P.two_le_n0; omega
  have hη0 : 0 ≤ eta P c n := by
    unfold eta etaOfCoshm1
    exact div_nonneg (Real.arcosh_nonneg (by linarith only [le_max_right (coshm1 P c n) 0])) (by positivity)
  refine h P c Cθ t t1 t2 t3 w w1 w2 n d v (epsU P c) (eta P c n) (coshm1 P c n) hCθ hν hc h3a hS hnode hW
    (fun k hk0 hk1 hk2 => hwex k hk0 (by have h3 : (P.n0 : ℝ) < k := (by exact_mod_cast hk0); linarith only [h3, h3a, ha0]) hk2) hwbr (hxd n hn2 (by omega)) (fun k _ _ => le_rfl) hdisp (fun k => ?_) hS5 hS1 hinv hn hnN hnn0 hcosh hη0
    (coshm1_eq_sinh hcosh) hη4 hη2 hxj hq hΛ hcell hpref
  by_cases hk : 2 ≤ k
  · exact hAe k hk
  · have : epsU P c k = 0 := by
      have h : ¬(2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c) := fun h => hk h.1
      simp only [epsU, h, ite_false]
    rw [this, zero_pow two_ne_zero]; exact mul_nonneg hCs (lam_pos' (by linarith only [hc])).le

set_option maxHeartbeats 1600000 in
theorem mid_pt_allOf (D : OuterStrip.UpperDatum) {C0 C1 Cs CT Ca K a0 : ℝ} {na : ℕ} (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1)
    (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca) (hK : 0 ≤ K) :
    ∃ n1 A B B0 Ea : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ B0 ∧ 0 ≤ Ea ∧
      ∀ (P : UpperParams) (c Cθ : ℝ) (t t1 t2 t3 w w1 w2 : ℝ → ℝ) (n : ℕ) (d v : ℝ),
        0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c → 3 * a0 ≤ (P.n0 : ℝ) →
        ScaleHyp t t1 t2 t3 C0 →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → t k = -UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k) →
        WeightHyp w w1 w2 C0 →
        (∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → k ≤ Nsplit P.toCutoffParams c →
          w (k : ℝ) = UpperE8.epsUOf D P c k ^ 2) →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < k → 2 * k ≤ 3 * Nsplit P.toCutoffParams c →
          |w (k : ℝ) - UpperE8.epsUOf D P c k ^ 2| ≤
            Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * t1 (k : ℝ) ^ 2) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
          UpperE8.epsUOf D P c k = t1 (k : ℝ) / deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ) *
            (OuterStrip.etaOf D P c k * UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ))) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        (∀ k : ℕ, 2 ≤ k → UpperE8.epsUOf D P c k ^ 2 ≤ Cs * lam c) →
        5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
            (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * (Cs * lam c) ^ 2 ≤
          K * (c⁻¹ * Real.log c) →
        K * (c⁻¹ * Real.log c) ≤ 1 →
        (∀ m : ℕ, na ≤ m → |1 / airyAi' (airyZero m) ^ 2 - kappaComb * airySite1 m| ≤
          Ca * (m : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 m)) →
        n1 ≤ (n : ℝ) → n ≤ Nsplit P.toCutoffParams c → P.n0 < n →
        0 < OuterStrip.coshm1Of D P c n → OuterStrip.etaOf D P c n < 1 / 4 →
        OuterStrip.etaOf D P c n ^ 2 ≤ C1 * lam c * (n : ℝ) ^ (2 / 3 : ℝ) →
        0 < UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c n →
        |deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n / UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c n - 1| ≤
          CT * (n : ℝ) ^ (-2 : ℝ) →
        A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) ≤ 1 / 2 →
        AiryCell n v → 0 ≤ v - |airyZero 1| - d →
        (1 - (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)))) *
          (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
            1 / 2 * AbaseWtip d v * OuterStrip.coshm1Of D P c n) ≤
        (UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)).re := by
  obtain ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, h⟩ := mid_pt_all_genU (C0 := C0) (C1 := C1) (Cs := Cs) (CT := CT)
    (Ca := Ca) (K := K) (a0 := a0) (na := na) hC0 ha0 hC1 hCs hCT hCa hK
  refine ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, ?_⟩
  intro P c Cθ t t1 t2 t3 w w1 w2 n d v hCθ hν hc h3a hS hnode hW hwex hwbr hxd hdisp hAe hS5 hS1 hinv hn hnN
    hnn0 hcosh hη4 hη2 hxj hq hΛ hcell hpref
  have hn2 : 2 ≤ n := by have := P.two_le_n0; omega
  have hη0 : 0 ≤ OuterStrip.etaOf D P c n := by
    unfold OuterStrip.etaOf etaOfCoshm1
    exact div_nonneg (Real.arcosh_nonneg (by linarith only [le_max_right (OuterStrip.coshm1Of D P c n) 0])) (by positivity)
  refine h P c Cθ t t1 t2 t3 w w1 w2 n d v (UpperE8.epsUOf D P c) (OuterStrip.etaOf D P c n) (OuterStrip.coshm1Of D P c n)
    (UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c) (UpperE8.epsUOf D P c)
    (deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (n : ℝ))
    (UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ)) (UpperE8.wtip_tail_hypOf D P c)
    (fun k _ hk => by unfold UpperE8.uSiteOf; rw [if_pos hk])
    (fun k hk => by unfold UpperE8.epsUOf; rw [if_neg (fun h => absurd h.2 (by omega))]) hCθ hν hc h3a hS hnode hW
    (fun k hk0 hk1 hk2 => hwex k hk0 (by have h3 : (P.n0 : ℝ) < k := (by exact_mod_cast hk0); linarith only [h3, h3a, ha0]) hk2) hwbr (hxd n hn2 (by omega)) (fun k _ _ => le_rfl) hdisp (fun m h3 h4 hA => UpperE8.t1_rel_airyOf D.toOuterTipDatum hC0 hS P.toCutoffParams c hnode (Cd := Cs) (Λ := lam c) hdisp
      (n := m) h3 h4 hA) (fun k => ?_) hS5 hS1 hinv hn hnN hnn0 hcosh hη0
    (coshm1_eq_sinh_gen hcosh) hη4 hη2 hxj hq hΛ hcell hpref
  by_cases hk : 2 ≤ k
  · exact hAe k hk
  · have : UpperE8.epsUOf D P c k = 0 := by
      have h : ¬(2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c) := fun h => hk h.1
      simp only [UpperE8.epsUOf, h, ite_false]
    rw [this, zero_pow two_ne_zero]; exact mul_nonneg hCs (lam_pos' (by linarith only [hc])).le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAll.mid_pt_allOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_pt_allOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAll.mid_pt_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_pt_all

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAll
