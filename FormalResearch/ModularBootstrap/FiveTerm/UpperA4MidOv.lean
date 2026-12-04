module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCore
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGeom

/-!
# FIVE-U assembly A4: the pointwise Mid cell floor on the whole Voronoi cell

`mid_pt_ov`: `mid_pt_core` for every `v` of `AiryCell n` (`v ≠ |a_n|`), not only in the curve cell.  For `v` outside the curve cell
the comb is taken at the clamp `v'` of `v` to the curve cell (`UpperA4MidGeom.overflow_geom`: `|v - v'| ≤ 2 K_0 σ/n`, both at
distance `≥ 3σ/8` from `|a_n|`); the node product is shifted by `prod_shift_airy`, the Euler factor by `eul_shift`, and the resulting
`Eov` is absorbed by `λ n^{-1/3}` and by `|v - |a_n|| n^{-2/3}` (`1/n ≲ |v - |a_n|| n^{-2/3}` since `|v - |a_n|| ≥ 3σ/8 ≳ n^{-1/3}`).
Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOv

open FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm UpperA4MidGeom UpperA4MidShift

/-- The three overflow terms against `λ q` and `δv`, `q = n^{-1/3}`. -/
lemma ov_bound {κ K0 Cs lam q σ n en D : ℝ} (hκ : 0 < κ) (hK0 : 1 ≤ K0) (hCs : 0 ≤ Cs) (hlam : 0 < lam)
    (hq : 0 < q) (hq3 : q ^ 3 * n = 1) (hn : 1 ≤ n) (hσ1 : κ * q / 8 ≤ σ) (hσ2 : σ ≤ 60000 * (κ * q))
    (hen0 : 0 ≤ en) (hen : en ≤ Cs * lam) (hD : 3 / 8 * σ ≤ D) :
    4 * π * (2 * σ * K0 / n / σ) + 2 * (2 * σ * K0 / n) * en / (3 / 8 * σ) ^ 3 +
        128 * (Cs * lam) * (2 * σ * K0 / n) * (n + 1) ≤
      (2048 * 64 / 27 * K0 * Cs / κ ^ 2 + 512 * 60000 * κ * Cs * K0) * (lam * q) +
        8 * π * K0 * 64 / (3 * κ) * (D * q ^ 2) := by
  have hn0 : 0 < n := by linarith only [hn]
  have hσ : 0 < σ := lt_of_lt_of_le (by positivity) hσ1
  have hpi := Real.pi_pos
  have hqn : q ^ 3 = 1 / n := by field_simp; linarith only [hq3]
  -- term A
  have hA : 4 * π * (2 * σ * K0 / n / σ) = 8 * π * K0 * q ^ 3 := by
    rw [hqn]; field_simp; ring
  have hA2 : 8 * π * K0 * q ^ 3 ≤ 8 * π * K0 * 64 / (3 * κ) * (D * q ^ 2) := by
    have h1 : 3 * κ * q / 64 ≤ D := by linarith only [hσ1, hD]
    have h2 : 3 * κ / 64 * q ^ 3 ≤ D * q ^ 2 := by nlinarith only [h1, sq_nonneg q, hq]
    have e : 8 * π * K0 * 64 / (3 * κ) * (D * q ^ 2) = 8 * π * K0 * 64 / (3 * κ) * (D * q ^ 2) := rfl
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : 0 ≤ 8 * π * K0 * 64 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left h2 this]
  -- term B
  have hB : 2 * (2 * σ * K0 / n) * en / (3 / 8 * σ) ^ 3 = 2048 / 27 * K0 * en / (σ ^ 2 * n) := by
    field_simp; ring
  have hinv : 1 / (σ ^ 2 * n) ≤ 64 * q / κ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (κ * q / 8) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (by positivity) hσ1 2
    have : κ ^ 2 * q ^ 2 / 64 * n * q = κ ^ 2 / 64 := by
      have : κ ^ 2 * q ^ 2 / 64 * n * q = κ ^ 2 / 64 * (q ^ 3 * n) := by ring
      rw [this, hq3]; ring
    nlinarith only [mul_le_mul_of_nonneg_right h1 (mul_pos hn0 hq).le, this]
  have hB2 : 2048 / 27 * K0 * en / (σ ^ 2 * n) ≤ 2048 * 64 / 27 * K0 * Cs / κ ^ 2 * (lam * q) := by
    have : 2048 / 27 * K0 * en / (σ ^ 2 * n) = 2048 / 27 * K0 * en * (1 / (σ ^ 2 * n)) := by ring
    rw [this]
    have h1 : en * (1 / (σ ^ 2 * n)) ≤ (Cs * lam) * (64 * q / κ ^ 2) :=
      mul_le_mul hen hinv (by positivity) (by positivity)
    have h0 : 0 ≤ 2048 / 27 * K0 := by positivity
    calc 2048 / 27 * K0 * en * (1 / (σ ^ 2 * n)) = 2048 / 27 * K0 * (en * (1 / (σ ^ 2 * n))) := by ring
      _ ≤ 2048 / 27 * K0 * ((Cs * lam) * (64 * q / κ ^ 2)) := mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by field_simp
  -- term C
  have hC : 128 * (Cs * lam) * (2 * σ * K0 / n) * (n + 1) ≤ 512 * 60000 * κ * Cs * K0 * (lam * q) := by
    have h1 : (n + 1) / n ≤ 2 := by rw [div_le_iff₀ hn0]; linarith only [hn]
    have e : 128 * (Cs * lam) * (2 * σ * K0 / n) * (n + 1) = 256 * (Cs * lam) * σ * K0 * ((n + 1) / n) := by
      field_simp; ring
    rw [e]
    have h0 : 0 ≤ 256 * (Cs * lam) * σ * K0 := by positivity
    calc 256 * (Cs * lam) * σ * K0 * ((n + 1) / n) ≤ 256 * (Cs * lam) * σ * K0 * 2 :=
          mul_le_mul_of_nonneg_left h1 h0
      _ = 512 * (Cs * lam) * σ * K0 := by ring
      _ ≤ 512 * (Cs * lam) * (60000 * (κ * q)) * K0 := by
          have h2 : 0 ≤ 512 * (Cs * lam) * K0 := by positivity
          nlinarith only [mul_le_mul_of_nonneg_left hσ2 h2]
      _ = _ := by ring
  rw [hA, hB]
  linarith only [hA2, hB2, hC]

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE8 FormalResearch.ModularBootstrap.FiveTerm.UpperA4Wpt
  FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCore

set_option maxHeartbeats 1600000 in
set_option maxHeartbeats 1600000 in
theorem mid_pt_ov_genU {C0 C1 Cs CT Ca K a0 : ℝ} {na : ℕ} (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1)
    (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca) (hK : 0 ≤ K) :
    ∃ n1 A B B0 Ea : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ B0 ∧ 0 ≤ Ea ∧
      ∀ (P : UpperParams) (c Cθ : ℝ) (t t1 t2 t3 w w1 w2 : ℝ → ℝ) (n : ℕ) (d v : ℝ) (ew : ℕ → ℝ) (η cm : ℝ) (u e : ℕ → ℝ) (dchi x1 : ℝ),
        Upper.Window.AiryProdTailHypothesis 1 u e →
        (∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c → u k = airyZero k) →
        (∀ k : ℕ, 2 * Nsplit P.toCutoffParams c < k → e k = 0) →
        0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c → 3 * a0 ≤ (P.n0 : ℝ) →
        ScaleHyp t t1 t2 t3 C0 →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → t k = -u k) →
        WeightHyp w w1 w2 C0 →
        (∀ k : ℕ, P.n0 < k → n - n / 3 ≤ k → k ≤ Nsplit P.toCutoffParams c →
          w (k : ℝ) = ew k ^ 2) →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < k → 2 * k ≤ 3 * Nsplit P.toCutoffParams c →
          |w (k : ℝ) - ew k ^ 2| ≤
            Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * t1 (k : ℝ) ^ 2) →
        ew n = t1 (n : ℝ) / dchi * (η * x1) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → ew k ^ 2 ≤ e k ^ 2) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - u k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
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
        AiryCell n v → v ≠ |airyZero n| → 0 ≤ v - |airyZero 1| - d →
        (1 - (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)))) *
          (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
            1 / 2 * AbaseWtip d v * cm) ≤
        (Upper.Window.airyWindowProd 1 (airyZero 1 - d) u e ((-v : ℝ) : ℂ)).re := by
  obtain ⟨n1c, Ac, Bc, B0c, Eac, hAc, hBc, hB0c, hEac, hcore⟩ := mid_pt_core_genU (C0 := C0) (C1 := C1) (Cs := Cs)
    (CT := CT) (Ca := Ca) (K := K) (a0 := a0) (na := na) hC0 ha0 hC1 hCs hCT hCa hK
  have hκ : 0 < kappaComb := kappaComb_pos
  have hpi := Real.pi_pos
  have hK0 := K0g_ge
  obtain ⟨Cov, hCov⟩ : ∃ x : ℝ, x = 2048 * 64 / 27 * K0g * Cs / kappaComb ^ 2 + 512 * 60000 * kappaComb * Cs * K0g :=
    ⟨_, rfl⟩
  obtain ⟨Cov3, hCov3⟩ : ∃ x : ℝ, x = 8 * π * K0g * 64 / (3 * kappaComb) := ⟨_, rfl⟩
  have hCov0 : 0 ≤ Cov := by rw [hCov]; positivity
  have hCov30 : 0 ≤ Cov3 := by rw [hCov3]; positivity
  refine ⟨max n1c (8 * K0g), Ac + Cov, Bc, B0c, Eac + Cov3, by positivity, hBc, hB0c, by positivity, ?_⟩
  intro P c Cθ t t1 t2 t3 w w1 w2 n d v ew η cm u e dchi x1 hH hu0 he0 hCθ hν hc h3a hS hnode hW hwex hwbr hxd hesm hdisp ht1 hAe hS5 hS1 hinv hn hnN hnn0
    hcosh hη0 hcmη hη4 hη2 hxj hq hΛ hcell hvne hpref
  have hn1c : n1c ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn8 : 8 * K0g ≤ (n : ℝ) := (le_max_right _ _).trans hn
  have hn2r : (2 : ℝ) ≤ n := by linarith only [hn8, hK0]
  have hn2 : 2 ≤ n := by exact_mod_cast hn2r
  have hn0r : (0 : ℝ) < n := by linarith only [hn2r]
  have hc0 : 0 < c := by linarith only [hc]
  have hlam := lam_pos' hc0
  have hε0 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.2 hc0.le) (Real.log_nonneg hc)
  have hp0 : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg hn0r.le _
  have hq0 : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
  have hS1nn : 0 ≤ (n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c := by positivity
  have hΛc : Ac * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          Bc * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B0c * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) ≤ 1 / 2 := by
    have := mul_nonneg hCov0 hS1nn
    linarith only [hΛ, this]
  have hσ := sigma_pos n (by omega)
  set σ := kappaComb * airySite1 n with hσd
  -- the nonnegativity of the bracket
  have hvpos : 0 < v := by
    obtain ⟨h1, -⟩ := hcell
    have : 0 < |airyZero (n - 1)| := abs_pos.2 (airyZero_neg (n - 1)).ne
    have : 0 < |airyZero n| := abs_pos.2 (airyZero_neg n).ne
    linarith only [h1, ‹0 < |airyZero (n - 1)|›, this]
  have hX : 0 ≤ airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
      1 / 2 * AbaseWtip d v * cm := by
    have hpref0 : 0 ≤ (v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2 := by positivity
    have : 0 ≤ AbaseWtip d v := by unfold AbaseWtip; positivity
    have := hcosh.le
    positivity
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
      1 / 2 * AbaseWtip d v * cm := ⟨_, rfl⟩
  rw [← hXd] at hX ⊢
  have hnear := cell_near hn2 (by linarith only [hn8, hK0]) hcell
  have hvn0 : ∀ x : ℝ, abs ((|airyZero n| - x) / σ) = abs (x - |airyZero n|) / σ := fun x => by
    rw [abs_div, abs_of_pos hσ, abs_sub_comm]
  have hςb : abs ((|airyZero n| - v) / σ) ≤ 3 / 4 := by
    rw [hvn0, div_le_iff₀ hσ]; linarith only [hnear, hσ]
  -- the core at a clamp point
  have hcoreapp : ∀ v' Eov : ℝ, 0 ≤ Eov → v' ≠ |airyZero n| → kappaComb * airySite ((n : ℝ) - 1 / 2) ≤ v' →
      v' ≤ kappaComb * airySite ((n : ℝ) + 1 / 2) →
      (Real.sin (π * ((|airyZero n| - v) / σ)) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / σ ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v) / σ)) ^ 2 *
          ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + ew k ^ 2 / (-v' - airyZero k) ^ 2) ≤
        Real.exp Eov *
          ((Real.sin (π * ((|airyZero n| - v') / σ)) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / σ ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v') / σ)) ^ 2) *
          ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + ew k ^ 2 / (-v - airyZero k) ^ 2) →
      (1 - (Ac * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Eac * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            Bc * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0c * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) + Eov)) * X ≤
        (Upper.Window.airyWindowProd 1 (airyZero 1 - d) u e ((-v : ℝ) : ℂ)).re := by
    intro v' Eov hEov hv'ne hx1 hx2 hsh
    have hsc := hcore P c Cθ t t1 t2 t3 w w1 w2 n d v v' Eov ew η cm u e dchi x1 hH hu0 he0 hCθ hν hc h3a hS hnode hW hwex hwbr hxd hesm hdisp ht1 hAe hS5
      hS1 hinv hn1c hnN hnn0 hcosh hη0 hcmη hη4 hη2 hxj hq hΛc hcell hvne hpref hEov hv'ne
      (by rw [le_div_iff₀ hκ]; linarith only [hx1]) (by rw [div_le_iff₀ hκ]; linarith only [hx2]) hςb hsh
    rw [hXd]; exact hsc
  have hAk : ∀ k : ℕ, ew k ^ 2 ≤ Cs * lam c := hAe
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = (n : ℝ) ^ (-(1 / 3) : ℝ) := ⟨_, rfl⟩
  have hqpos : 0 < q := by rw [hqd]; exact Real.rpow_pos_of_pos hn0r _
  have hq3 : q ^ 3 * n = 1 := by
    rw [hqd, ← Real.rpow_natCast, ← Real.rpow_mul hn0r.le]
    norm_num
    rw [← Real.rpow_add_one hn0r.ne']; norm_num
  have hq2 : (n : ℝ) ^ (-(2 / 3) : ℝ) = q ^ 2 := by
    rw [hqd, ← Real.rpow_natCast, ← Real.rpow_mul hn0r.le]; norm_num
  have hσ1 : kappaComb * q / 8 ≤ σ := by
    have h := airySite1_lower (t := (n : ℝ)) (by linarith only [hn2r])
    rw [hσd, hqd]
    have := mul_le_mul_of_nonneg_left h hκ.le
    linarith only [this]
  have hσ2 : σ ≤ 60000 * (kappaComb * q) := by
    have h := UpperE8.airySite1_upper (t := (n : ℝ)) (by linarith only [hn2r])
    rw [hσd, hqd]
    have := mul_le_mul_of_nonneg_left h hκ.le
    linarith only [this]
  have hδv : abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ) = abs (v - |airyZero n|) * q ^ 2 := by rw [hq2]
  have hqlam : lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) = lam c * q := by rw [hqd]
  have hn8' : 8 * K0g ≤ (n : ℝ) := hn8
  by_cases hin : kappaComb * airySite ((n : ℝ) - 1 / 2) ≤ v ∧ v ≤ kappaComb * airySite ((n : ℝ) + 1 / 2)
  · have hmain := hcoreapp v 0 le_rfl hvne hin.1 hin.2 (by simp)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hX) hmain
    have h1 := mul_nonneg hCov0 hS1nn
    have h2 := mul_nonneg hCov30 (mul_nonneg (abs_nonneg (v - |airyZero n|)) (Real.rpow_nonneg hn0r.le (-(2 / 3) : ℝ)))
    nlinarith only [h1, h2]
  · obtain ⟨v', hv'1, hv'2, hδ, hρv, hρv', hv'near⟩ := overflow_geom hn2 hn8 hcell hin
    obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = 2 * σ * K0g / n := ⟨_, rfl⟩
    rw [← hδd] at hδ
    have hδ0 : 0 ≤ δ := by rw [hδd]; have := K0g_pos; positivity
    have hρ : 0 < 3 / 8 * σ := by positivity
    have hv'ne : v' ≠ |airyZero n| := fun h => by
      rw [h, sub_self, abs_zero] at hρv'; linarith only [hρv', hρ]
    have hPr := prod_shift_airy (n := n) (L := 2 * Nsplit P.toCutoffParams c) hn2
      (e := fun k => ew k ^ 2) (v := v) (v' := v') (δ := δ) (ρ := 3 / 8 * σ) (Eb := Cs * lam c)
      (fun k => sq_nonneg _) hAk hρ hδ hρv hρv'
      (fun k hk hkn => far_dist hn2 hn8' hnear hk hkn) (fun k hk hkn => far_dist hn2 hn8' hv'near hk hkn)
    have hς1 : 1 / 4 ≤ abs ((|airyZero n| - v) / σ) := by
      rw [hvn0, le_div_iff₀ hσ]; linarith only [hρv, hσ]
    have hς1' : 1 / 4 ≤ abs ((|airyZero n| - v') / σ) := by
      rw [hvn0, le_div_iff₀ hσ]; linarith only [hρv', hσ]
    have hς2' : abs ((|airyZero n| - v') / σ) ≤ 3 / 4 := by
      rw [hvn0, div_le_iff₀ hσ]; linarith only [hv'near, hσ]
    have hτ : abs ((|airyZero n| - v) / σ - (|airyZero n| - v') / σ) ≤ δ / σ := by
      have e : (|airyZero n| - v) / σ - (|airyZero n| - v') / σ = (v' - v) / σ := by ring
      rw [e, abs_div, abs_of_pos hσ, abs_sub_comm]
      exact div_le_div_of_nonneg_right hδ hσ.le
    have hEul := eul_shift (S := Real.sinh (π * Real.sqrt (w n / σ ^ 2)) ^ 2) (sq_nonneg _) hς1 hςb hς1' hς2' hτ
    have hov := ov_bound (κ := kappaComb) (K0 := K0g) (Cs := Cs) (lam := lam c) (q := q) (σ := σ) (n := (n : ℝ))
      (en := ew n ^ 2) (D := abs (v - |airyZero n|)) hκ hK0 hCs hlam hqpos hq3 (by linarith only [hn2r]) hσ1 hσ2
      (sq_nonneg _) (hAk n) hρv
    rw [← hδd] at hov
    obtain ⟨Eov, hEovd⟩ : ∃ E : ℝ, E = 4 * π * (δ / σ) + (2 * δ * ew n ^ 2 / (3 / 8 * σ) ^ 3 +
        128 * (Cs * lam c) * δ * ((n : ℝ) + 1)) := ⟨_, rfl⟩
    have hEov0 : 0 ≤ Eov := by rw [hEovd]; positivity
    have hshift : (Real.sin (π * ((|airyZero n| - v) / σ)) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / σ ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v) / σ)) ^ 2 *
          ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + ew k ^ 2 / (-v' - airyZero k) ^ 2) ≤
        Real.exp Eov *
          ((Real.sin (π * ((|airyZero n| - v') / σ)) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / σ ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v') / σ)) ^ 2) *
          ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + ew k ^ 2 / (-v - airyZero k) ^ 2) := by
      have hPr0 : 0 ≤ ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
          (1 + ew k ^ 2 / (-v - airyZero k) ^ 2) := Finset.prod_nonneg fun k _ => by positivity
      have hPr0' : 0 ≤ ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
          (1 + ew k ^ 2 / (-v' - airyZero k) ^ 2) := Finset.prod_nonneg fun k _ => by positivity
      have hEu0 : 0 ≤ Real.exp (4 * π * (δ / σ)) * ((Real.sin (π * ((|airyZero n| - v') / σ)) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / σ ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v') / σ)) ^ 2) := by positivity
      calc _ ≤ (Real.exp (4 * π * (δ / σ)) * ((Real.sin (π * ((|airyZero n| - v') / σ)) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / σ ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v') / σ)) ^ 2)) *
          (Real.exp (2 * δ * ew n ^ 2 / (3 / 8 * σ) ^ 3 + 128 * (Cs * lam c) * δ * ((n : ℝ) + 1)) *
            ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + ew k ^ 2 / (-v - airyZero k) ^ 2)) :=
            mul_le_mul hEul hPr hPr0' hEu0
        _ = _ := by
          have : Real.exp Eov = Real.exp (4 * π * (δ / σ)) *
              Real.exp (2 * δ * ew n ^ 2 / (3 / 8 * σ) ^ 3 + 128 * (Cs * lam c) * δ * ((n : ℝ) + 1)) := by
            rw [hEovd, Real.exp_add]
          rw [this]; ring
    have hmain := hcoreapp v' Eov hEov0 hv'ne hv'1 hv'2 hshift
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hX) hmain
    have h1 : Cov * (lam c * q) ≤ Cov * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) :=
      mul_le_mul_of_nonneg_left (by rw [hqlam]; linarith only [hp0, hε0]) hCov0
    have hEle : Eov ≤ Cov * (lam c * q) + Cov3 * (abs (v - |airyZero n|) * q ^ 2) := by
      rw [hEovd, hCov, hCov3]; linarith only [hov]
    rw [hδv] at *
    nlinarith only [h1, hEle]




set_option maxHeartbeats 1600000 in
set_option maxHeartbeats 1600000 in
theorem mid_pt_ov_gen {C0 C1 Cs CT Ca K a0 : ℝ} {na : ℕ} (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1)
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
        AiryCell n v → v ≠ |airyZero n| → 0 ≤ v - |airyZero 1| - d →
        (1 - (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)))) *
          (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
            1 / 2 * AbaseWtip d v * cm) ≤
        (Wtip P c d ((-v : ℝ) : ℂ)).re := by
  obtain ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, h⟩ := mid_pt_ov_genU (C0 := C0) (C1 := C1) (Cs := Cs) (CT := CT)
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
theorem mid_pt_ov {C0 C1 Cs CT Ca K a0 : ℝ} {na : ℕ} (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1)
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
        AiryCell n v → v ≠ |airyZero n| → 0 ≤ v - |airyZero 1| - d →
        (1 - (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)))) *
          (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
            1 / 2 * AbaseWtip d v * coshm1 P c n) ≤
        (Wtip P c d ((-v : ℝ) : ℂ)).re := by
  obtain ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, h⟩ := mid_pt_ov_gen (C0 := C0) (C1 := C1) (Cs := Cs) (CT := CT)
    (Ca := Ca) (K := K) (a0 := a0) (na := na) hC0 ha0 hC1 hCs hCT hCa hK
  refine ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, ?_⟩
  intro P c Cθ t t1 t2 t3 w w1 w2 n d v hCθ hν hc h3a hS hnode hW hwex hwbr hxd hdisp hAe hS5 hS1 hinv hn hnN
    hnn0 hcosh hη4 hη2 hxj hq hΛ hcell hvne hpref
  have hn2 : 2 ≤ n := by have := P.two_le_n0; omega
  have hη0 : 0 ≤ eta P c n := by
    unfold eta etaOfCoshm1
    exact div_nonneg (Real.arcosh_nonneg (by linarith only [le_max_right (coshm1 P c n) 0])) (by positivity)
  refine h P c Cθ t t1 t2 t3 w w1 w2 n d v (epsU P c) (eta P c n) (coshm1 P c n) hCθ hν hc h3a hS hnode hW
    (fun k hk0 hk1 hk2 => hwex k hk0 (by have h3 : (P.n0 : ℝ) < k := (by exact_mod_cast hk0); linarith only [h3, h3a, ha0]) hk2) hwbr (hxd n hn2 (by omega)) (fun k _ _ => le_rfl) hdisp (fun k => ?_) hS5 hS1 hinv hn hnN hnn0 hcosh hη0
    (coshm1_eq_sinh hcosh) hη4 hη2 hxj hq hΛ hcell hvne hpref
  by_cases hk : 2 ≤ k
  · exact hAe k hk
  · have : epsU P c k = 0 := by
      have h : ¬(2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c) := fun h => hk h.1
      simp only [epsU, h, ite_false]
    rw [this, zero_pow two_ne_zero]; exact mul_nonneg hCs (lam_pos' (by linarith only [hc])).le

set_option maxHeartbeats 1600000 in
theorem mid_pt_ovOf (D : OuterStrip.UpperDatum) {C0 C1 Cs CT Ca K a0 : ℝ} {na : ℕ} (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1)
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
        AiryCell n v → v ≠ |airyZero n| → 0 ≤ v - |airyZero 1| - d →
        (1 - (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)))) *
          (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
            1 / 2 * AbaseWtip d v * OuterStrip.coshm1Of D P c n) ≤
        (UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)).re := by
  obtain ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, h⟩ := mid_pt_ov_genU (C0 := C0) (C1 := C1) (Cs := Cs) (CT := CT)
    (Ca := Ca) (K := K) (a0 := a0) (na := na) hC0 ha0 hC1 hCs hCT hCa hK
  refine ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, ?_⟩
  intro P c Cθ t t1 t2 t3 w w1 w2 n d v hCθ hν hc h3a hS hnode hW hwex hwbr hxd hdisp hAe hS5 hS1 hinv hn hnN
    hnn0 hcosh hη4 hη2 hxj hq hΛ hcell hvne hpref
  have hn2 : 2 ≤ n := by have := P.two_le_n0; omega
  have hη0 : 0 ≤ OuterStrip.etaOf D P c n := by
    unfold OuterStrip.etaOf etaOfCoshm1
    exact div_nonneg (Real.arcosh_nonneg (by linarith only [le_max_right (OuterStrip.coshm1Of D P c n) 0])) (by positivity)
  refine h P c Cθ t t1 t2 t3 w w1 w2 n d v (UpperE8.epsUOf D P c) (OuterStrip.etaOf D P c n)
    (OuterStrip.coshm1Of D P c n) (UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c) (UpperE8.epsUOf D P c)
    (deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (n : ℝ))
    (UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ)) (UpperE8.wtip_tail_hypOf D P c)
    (fun k _ hk => by unfold UpperE8.uSiteOf; rw [if_pos hk])
    (fun k hk => by unfold UpperE8.epsUOf; rw [if_neg (fun h => absurd h.2 (by omega))])
    hCθ hν hc h3a hS hnode hW (fun k hk0 hk1 hk2 => hwex k hk0 (by have h3 : (P.n0 : ℝ) < k := (by exact_mod_cast hk0); linarith only [h3, h3a, ha0]) hk2) hwbr (hxd n hn2 (by omega)) (fun k _ _ => le_rfl) hdisp
    (fun m h3 h4 hA => UpperE8.t1_rel_airyOf D.toOuterTipDatum hC0 hS P.toCutoffParams c hnode (Cd := Cs) (Λ := lam c) hdisp
      (n := m) h3 h4 hA) (fun k => ?_) hS5 hS1 hinv hn hnN hnn0 hcosh hη0
    (coshm1_eq_sinh_gen hcosh) hη4 hη2 hxj hq hΛ hcell hvne hpref
  by_cases hk : 2 ≤ k
  · exact hAe k hk
  · have : UpperE8.epsUOf D P c k = 0 := by
      have h : ¬(2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c) := fun h => hk h.1
      simp only [UpperE8.epsUOf, h, ite_false]
    rw [this, zero_pow two_ne_zero]; exact mul_nonneg hCs (lam_pos' (by linarith only [hc])).le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOv.mid_pt_ovOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_pt_ovOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOv.mid_pt_ov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_pt_ov

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOv
