module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCForcing
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeChain

/-!
# Paper J, charts (Phase III, soft S3a-i): uniform PC model bounds and `O(h⁴)` bond symbol error

Source: `charts.tex` `thm:cha-PC`, `eq:cha-defect-odd`; `app_engine.tex` (`app:cha-PC`).

* `uniform_of_paf3_cube_pointwise`: a `PAF S 3` family that is pointwise `O(|h|³)` is uniformly `O(|h|³)`.
* `muEvenPoly_two`, `pcPiP_shift_sub`, `pcPiM_shift_sub`, `Fcas_pc_shift_sub`, `defectRow_pc_shift_sub`:
  coordinate shift `u ↦ u - u_c` and `q = 2` shift polynomial.
* `exists_thick_collar_deriv`: compactness extension of `dm/2 ≤ ζ' ≤ 2 dp` to `[-2η - ε₁, 2η + ε₁]`.
* `pcPP_taylor2_err`: `O(h⁴)` interior Taylor comparison `|pcPP(u_c + x, h) - (pcP0 x + h² pcP2 x)| ≤ CP h⁴`.
* `pc_model_uniform`: uniform model PC bounds on `K × [-δ₂, δ₂] × [-2η, 2η]` (`g0PC` bounds & Lipschitz,
  `Fcas - (-1) = O(h²)`, `defect1 = O(h³)`, `defect0 = h² A₂ + O(h³)` with `|A₂| ≤ C (|ζ² - 4 μ₀| + |ζ|)`,
  and `pcPiP`/`pcPiM` bounds).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.Engine
open FormalResearch.JacobiEigenvectors.TheoremA

/-! ### Section 1: `PAF S 3` cubic upgrade and coordinate-shift identities -/

/-- A `PAF S 3` family that is pointwise `O(|h|^3)` near `0` is uniformly `O(|h|^3)` on `S`. -/
lemma uniform_of_paf3_cube_pointwise {α : Type*} {S : Set α} {f : α → ℝ → ℝ}
    (hf : PAF S 3 f)
    (hpt : ∀ a ∈ S, ∃ C δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ → |f a h| ≤ C * |h| ^ 3) :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ h : ℝ, |h| < δ → |f a h| ≤ K * |h| ^ 3 := by
  obtain ⟨c, _, K, δ, _, _, hδ, _, _, hrem⟩ := hf.trunc
  refine ⟨K, δ, hδ, fun a ha h hh => ?_⟩
  obtain ⟨Cp, δp, hδp, Hpt⟩ := hpt a ha
  have hsum : ∀ t : ℝ, ∑ n ∈ Finset.range 3, c n a * t ^ n = c 0 a + c 1 a * t + c 2 a * t ^ 2 := fun t => by
    simp [Finset.sum_range_succ]
  have hpoly : ∀ t : ℝ, |t| < min δ δp →
      |c 0 a + c 1 a * t + c 2 a * t ^ 2| ≤ (|Cp| + |K|) * |t| ^ 3 := by
    intro t ht
    have h1 := hrem a ha t (lt_of_lt_of_le ht (min_le_left _ _))
    have h2 := Hpt t (lt_of_lt_of_le ht (min_le_right _ _))
    rw [hsum t] at h1
    have h3 : |c 0 a + c 1 a * t + c 2 a * t ^ 2| ≤ |f a t| + |f a t - (c 0 a + c 1 a * t + c 2 a * t ^ 2)| := by
      have e : c 0 a + c 1 a * t + c 2 a * t ^ 2 = f a t - (f a t - (c 0 a + c 1 a * t + c 2 a * t ^ 2)) := by ring
      calc _ = |f a t - (f a t - (c 0 a + c 1 a * t + c 2 a * t ^ 2))| := by rw [← e]
        _ ≤ _ := abs_sub _ _
    have hCp : Cp * |t| ^ 3 ≤ |Cp| * |t| ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hK : K * |t| ^ 3 ≤ |K| * |t| ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    linarith
  have hd : 0 < min δ δp := lt_min hδ hδp
  have hc0 : c 0 a = 0 := by
    have h0 := hpoly 0 (by simpa using hd)
    simp at h0; exact h0
  have hc1 : c 1 a = 0 := by
    by_contra hne
    have hpos : 0 < |c 1 a| := abs_pos.mpr hne
    set M : ℝ := |c 2 a| + |Cp| + |K| + 1
    set t : ℝ := min (min δ δp / 2) (min 1 (|c 1 a| / (2 * M)))
    have ht : 0 < t := lt_min (by linarith) (lt_min one_pos (by positivity))
    have ht_lt : |t| < min δ δp := by
      rw [abs_of_pos ht]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hp := hpoly t ht_lt
    rw [hc0, zero_add, abs_of_pos ht] at hp
    have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have htM : t * M ≤ |c 1 a| / 2 := by
      have h1 : t ≤ |c 1 a| / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    have htri : |c 1 a| * t ≤ |c 1 a * t + c 2 a * t ^ 2| + |c 2 a| * t ^ 2 := by
      have e : c 1 a * t = (c 1 a * t + c 2 a * t ^ 2) - c 2 a * t ^ 2 := by ring
      calc |c 1 a| * t = |c 1 a * t| := by rw [abs_mul, abs_of_pos ht]
        _ = |(c 1 a * t + c 2 a * t ^ 2) - c 2 a * t ^ 2| := by rw [← e]
        _ ≤ |c 1 a * t + c 2 a * t ^ 2| + |c 2 a * t ^ 2| := abs_sub _ _
        _ = |c 1 a * t + c 2 a * t ^ 2| + |c 2 a| * t ^ 2 := by rw [abs_mul, abs_pow, abs_of_pos ht]
    have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith
    have hbd : |c 1 a| * t ≤ M * t ^ 2 := by
      have : (|Cp| + |K|) * t ^ 3 ≤ (|Cp| + |K|) * t ^ 2 := mul_le_mul_of_nonneg_left ht3 (by positivity)
      dsimp only [M]; nlinarith [sq_nonneg t]
    nlinarith
  have hc2 : c 2 a = 0 := by
    by_contra hne
    have hpos : 0 < |c 2 a| := abs_pos.mpr hne
    set M : ℝ := |Cp| + |K| + 1
    set t : ℝ := min (min δ δp / 2) (|c 2 a| / (2 * M))
    have ht : 0 < t := lt_min (by linarith) (by positivity)
    have ht_lt : |t| < min δ δp := by
      rw [abs_of_pos ht]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hp := hpoly t ht_lt
    rw [hc0, hc1, zero_mul, add_zero, zero_add, abs_mul, abs_pow, abs_of_pos ht] at hp
    have htM : t * M ≤ |c 2 a| / 2 := by
      have h1 : t ≤ |c 2 a| / (2 * M) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    have hsq : 0 < t ^ 2 := sq_pos_of_pos ht
    have : |c 2 a| * t ^ 2 ≤ M * t ^ 3 := by dsimp only [M]; nlinarith [pow_pos ht 3]
    have : |c 2 a| ≤ M * t := by nlinarith
    linarith
  have hr := hrem a ha h hh
  rw [hsum h, hc0, hc1, hc2] at hr
  simpa using hr

lemma muEvenPoly_two (muS : ℕ → ℝ) (h : ℝ) :
    muEvenPoly muS 2 h = muS 0 + h ^ 2 * muS 1 := by
  unfold muEvenPoly
  norm_num

lemma pcPiP_shift_sub (ζ : ℝ → ℝ) (μh : ℝ → ℝ) (uc u h : ℝ) :
    pcPiP (fun v => ζ (v - uc)) μh u h = pcPiP ζ μh (u - uc) h := by
  rw [pcPiP_eq_wFlow, pcPiP_eq_wFlow]
  congr 1
  unfold pcStepUp
  split_ifs with h0
  · rw [show (fun v => ζ (v - uc)) = fun v => ζ (v + -uc) by rfl, deriv_comp_add_const]
    rfl
  · congr 1; ring_nf

lemma pcPiM_shift_sub (ζ : ℝ → ℝ) (μh : ℝ → ℝ) (uc u h : ℝ) :
    pcPiM (fun v => ζ (v - uc)) μh u h = pcPiM ζ μh (u - uc) h := by
  rw [pcPiM_eq_wFlow, pcPiM_eq_wFlow]
  congr 1
  unfold pcStepDn
  split_ifs with h0
  · rw [show (fun v => ζ (v - uc)) = fun v => ζ (v + -uc) by rfl, deriv_comp_add_const]
    rfl
  · congr 1; ring_nf

lemma Fcas_pc_shift_sub (pp : ℝ → ℝ → ℝ) (g ζ μh : ℝ → ℝ) (uc s h : ℝ) :
    Fcas pp (fun u _ => g (u - uc)) (fun _ _ => 0) (pcPiM (fun u => ζ (u - uc)) μh) s h =
      Fcas (fun x h' => pp (uc + x) h') (fun x _ => g x) (fun _ _ => 0) (pcPiM ζ μh) (s - uc) h := by
  rw [Fcas_g_formula, Fcas_g_formula, pcPiM_shift_sub]
  have e1 : uc + (s - uc) = s := by ring
  have e2 : s + h / 2 - uc = s - uc + h / 2 := by ring
  have e3 : s - h / 2 - uc = s - uc - h / 2 := by ring
  rw [e1, e2, e3]

lemma defectRow_pc_shift_sub (pp qq : ℝ → ℝ → ℝ) (g ζ μh : ℝ → ℝ) (uc u h : ℝ) (i : Fin 2) :
    defectRow pp qq (fun v _ => g (v - uc)) (fun _ _ => 0)
      (pcPiP (fun v => ζ (v - uc)) μh) (pcPiM (fun v => ζ (v - uc)) μh) u h i =
    defectRow (fun x h' => pp (uc + x) h') (fun x h' => qq (uc + x) h') (fun x _ => g x) (fun _ _ => 0)
      (pcPiP ζ μh) (pcPiM ζ μh) (u - uc) h i := by
  simp only [defectRow, vrow, rowMul, pcPiP_shift_sub, pcPiM_shift_sub]
  have e1 : uc + (u - uc) = u := by ring
  have e2 : uc + (u - uc + h / 2) = u + h / 2 := by ring
  have e3 : uc + (u - uc - h / 2) = u - h / 2 := by ring
  have e4 : u + h - uc = u - uc + h := by ring
  have e5 : u - h - uc = u - uc - h := by ring
  rw [e1, e2, e3, e4, e5]

/-! ### Section 2: Thickened collar derivative bounds and `O(h^4)` bond symbol comparison -/

/-- By compactness of `K × [-δ, δ]` and continuity of `∂_x ζ` on `[-2η - ε, 2η + ε]`, the derivative
bounds `dm/2 ≤ ∂_x ζ ≤ 2 dp` persist on a slightly thickened collar `[-2η - ε1, 2η + ε1]`. -/
lemma exists_thick_collar_deriv {Par : Type*} [TopologicalSpace Par] {K : Set Par}
    (hK : IsCompact K) {δ η ε dm dp : ℝ} (hη : 0 < η) (hε : 0 < ε) (hdm : 0 < dm) (hdmp : dm ≤ dp)
    {ζ : Par → ℝ → ℝ → ℝ}
    (hζ_jet : JetFam (K ×ˢ Icc (-δ) δ) (Icc (-2 * η - ε) (2 * η + ε)) 6 (fun p => ζ p.1 p.2))
    (hζ_deriv : ∀ μ ∈ K, ∀ α ∈ Icc (-δ) δ, ∀ x ∈ Icc (-2 * η) (2 * η), dm ≤ deriv (ζ μ α) x ∧ deriv (ζ μ α) x ≤ dp) :
    ∃ ε1 : ℝ, 0 < ε1 ∧ ε1 ≤ ε / 2 ∧
      ∀ μ ∈ K, ∀ α ∈ Icc (-δ) δ, ∀ x ∈ Icc (-2 * η - ε1) (2 * η + ε1),
        dm / 2 ≤ deriv (ζ μ α) x ∧ deriv (ζ μ α) x ≤ 2 * dp := by
  set KP := K ×ˢ Icc (-δ) δ
  set E := Icc (-2 * η - ε) (2 * η + ε)
  set I2e := Icc (-2 * η - ε / 2) (2 * η + ε / 2)
  have hE_lt : -2 * η - ε < 2 * η + ε := by linarith
  have hI2e_lt : -2 * η - ε / 2 < 2 * η + ε / 2 := by linarith
  have hζ1_J : JetFam KP I2e 5 (fun p x => deriv (ζ p.1 p.2) x) :=
    (JetFam.iterate_deriv_interior hE_lt hI2e_lt (by linarith) (by linarith) 1 hζ_jet).congr fun _ _ _ _ => by simp
  have hζ2_J : JetFam KP I2e 4 (fun p x => deriv^[2] (ζ p.1 p.2) x) :=
    JetFam.iterate_deriv_interior hE_lt hI2e_lt (by linarith) (by linarith) 2 hζ_jet
  obtain ⟨M2, hM2⟩ := ((hK.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn hζ2_J.cont
  set L2 : ℝ := max M2 0 + 1
  have hL2 : 0 < L2 := by positivity
  set ε1 : ℝ := min (ε / 2) (dm / (2 * L2))
  have hε1 : 0 < ε1 := lt_min (by linarith) (by positivity)
  have hε1_le : ε1 ≤ ε / 2 := min_le_left _ _
  have hε1_dm : L2 * ε1 ≤ dm / 2 := by
    have h1 : ε1 ≤ dm / (2 * L2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  refine ⟨ε1, hε1, hε1_le, fun μ hμ α hα x hx => ?_⟩
  have hM2_on : ∀ y ∈ I2e, |deriv (deriv (ζ μ α)) y| ≤ L2 := fun y hy => by
    have h1 := hM2 ((μ, α), y) ⟨⟨hμ, hα⟩, hy⟩
    rw [Real.norm_eq_abs] at h1
    change |deriv^[2] (ζ μ α) y| ≤ L2
    linarith [le_max_left M2 0]
  have hdiff_d : ∀ y ∈ I2e, DifferentiableAt ℝ (deriv (ζ μ α)) y := fun y hy => by
    have hcd : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (ζ μ α) y :=
      ((hζ_jet.1 (μ, α) ⟨hμ, hα⟩).of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 6)).contDiffAt
        (Icc_mem_nhds (by linarith [hy.1]) (by linarith [hy.2]))
    exact (hcd.derivWithin (m := ((1 : ℕ) : WithTop ℕ∞)) (by norm_num)).differentiableAt (by simp)
  have hlip : ∀ y1 ∈ I2e, ∀ y2 ∈ I2e, |deriv (ζ μ α) y2 - deriv (ζ μ α) y1| ≤ L2 * |y2 - y1| := by
    intro y1 hy1 y2 hy2
    wlog hle : y1 ≤ y2 generalizing y1 y2
    · have := this y2 hy2 y1 hy1 (le_of_not_ge hle)
      rwa [abs_sub_comm y1 y2, abs_sub_comm (deriv (ζ μ α) y1) (deriv (ζ μ α) y2)] at this
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (deriv (ζ μ α)) hlt
      ((hζ1_J.1 (μ, α) ⟨hμ, hα⟩).continuousOn.mono (Icc_subset_Icc hy1.1 hy2.2))
      (fun y hy => (hdiff_d y ⟨hy1.1.trans hy.1.le, hy.2.le.trans hy2.2⟩).differentiableWithinAt)
    have hsub : 0 < y2 - y1 := sub_pos.mpr hlt
    have heq' : deriv (ζ μ α) y2 - deriv (ζ μ α) y1 = deriv (deriv (ζ μ α)) ξ * (y2 - y1) :=
      ((eq_div_iff hsub.ne').mp hEq).symm
    rw [heq', abs_mul, abs_of_pos hsub]
    exact mul_le_mul_of_nonneg_right (hM2_on ξ ⟨hy1.1.trans hξ.1.le, hξ.2.le.trans hy2.2⟩) hsub.le
  set x0 : ℝ := max (-2 * η) (min (2 * η) x)
  have hx0_in : x0 ∈ Icc (-2 * η) (2 * η) := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hx0_e : x0 ∈ I2e := ⟨by linarith [hx0_in.1], by linarith [hx0_in.2]⟩
  have hx_e : x ∈ I2e := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdist : |x - x0| ≤ ε1 := by
    rw [abs_le]; constructor <;> simp only [x0]
    · rcases le_total x (2 * η) with h | h
      · rw [min_eq_right h]; rcases le_total (-2 * η) x with h' | h'
        · rw [max_eq_right h']; linarith
        · rw [max_eq_left h']; linarith [hx.1]
      · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
    · rcases le_total x (2 * η) with h | h
      · rw [min_eq_right h]; rcases le_total (-2 * η) x with h' | h'
        · rw [max_eq_right h']; linarith
        · rw [max_eq_left h']; linarith
      · rw [min_eq_left h, max_eq_right (by linarith)]; linarith [hx.2]
  have hd0 := hζ_deriv μ hμ α hα x0 hx0_in
  have hdiff := (hlip x0 hx0_e x hx_e).trans (mul_le_mul_of_nonneg_left hdist hL2.le)
  have hdiff' := abs_le.mp (hdiff.trans hε1_dm)
  constructor <;> linarith

/-- Elementary scalar `O(h⁴)` Taylor bound for `√(P₀² + 2 P₀ P₂ h² + R)`. -/
private lemma sqrt_taylor2_bound {P0 P2 R e0 B2 CR h : ℝ}
    (he0 : 0 < e0) (hP0 : e0 ≤ P0) (_hB2 : 0 ≤ B2) (hCR : 0 ≤ CR)
    (hP2 : |P2| ≤ B2) (hR : |R| ≤ CR * h ^ 3)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hdel : |2 * P0 * (h ^ 2 * P2) + R| ≤ e0 ^ 2 / 2)
    (hhP2 : |h ^ 2 * P2| ≤ e0 / 4) :
    |Real.sqrt (P0 ^ 2 + 2 * P0 * (h ^ 2 * P2) + R) - (P0 + h ^ 2 * P2)| ≤
      (CR + B2 ^ 2) / e0 * h ^ 3 := by
  set A := P0 ^ 2 + 2 * P0 * (h ^ 2 * P2) + R
  have hP0_sq : e0 ^ 2 ≤ P0 ^ 2 := pow_le_pow_left₀ he0.le hP0 2
  have hA_ge : e0 ^ 2 / 2 ≤ A := by
    have h1 := (abs_le.mp hdel).1
    dsimp only [A]; linarith only [hP0_sq, h1]
  have hA_nn : 0 ≤ A := le_trans (by positivity) hA_ge
  have hsqA_ge : e0 / 2 ≤ Real.sqrt A := by
    have h1 : (e0 / 2) ^ 2 ≤ A := by nlinarith only [he0, hA_ge]
    calc e0 / 2 = Real.sqrt ((e0 / 2) ^ 2) := (Real.sqrt_sq (by linarith only [he0])).symm
      _ ≤ Real.sqrt A := Real.sqrt_le_sqrt h1
  have hP0_add : e0 / 2 ≤ P0 + h ^ 2 * P2 := by
    have h1 := (abs_le.mp hhP2).1
    linarith only [hP0, h1, he0]
  have hden : e0 ≤ Real.sqrt A + (P0 + h ^ 2 * P2) := by linarith only [hsqA_ge, hP0_add]
  have hdiff : Real.sqrt A - (P0 + h ^ 2 * P2) =
      (R - (h ^ 2 * P2) ^ 2) / (Real.sqrt A + (P0 + h ^ 2 * P2)) := by
    have hne : Real.sqrt A + (P0 + h ^ 2 * P2) ≠ 0 := by linarith only [he0, hden]
    rw [eq_div_iff hne]
    have hsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_nn
    dsimp only [A] at hsq
    nlinarith only [hsq]
  rw [hdiff, abs_div, abs_of_pos (lt_of_lt_of_le he0 hden)]
  have hnum : |R - (h ^ 2 * P2) ^ 2| ≤ (CR + B2 ^ 2) * h ^ 3 := by
    have h1 : |(h ^ 2 * P2) ^ 2| ≤ B2 ^ 2 * h ^ 3 := by
      rw [abs_pow, abs_mul, abs_of_nonneg (sq_nonneg h)]
      have hsq : |P2| ^ 2 ≤ B2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hP2 2
      have h43 : h ^ 4 ≤ h ^ 3 := pow_le_pow_of_le_one hh0 hh1 (by norm_num)
      calc (h ^ 2 * |P2|) ^ 2 = |P2| ^ 2 * h ^ 4 := by ring
        _ ≤ B2 ^ 2 * h ^ 4 := mul_le_mul_of_nonneg_right hsq (by positivity)
        _ ≤ B2 ^ 2 * h ^ 3 := mul_le_mul_of_nonneg_left h43 (sq_nonneg B2)
    calc |R - (h ^ 2 * P2) ^ 2| ≤ |R| + |(h ^ 2 * P2) ^ 2| := abs_sub _ _
      _ ≤ CR * h ^ 3 + B2 ^ 2 * h ^ 3 := add_le_add hR h1
      _ = (CR + B2 ^ 2) * h ^ 3 := by ring
  calc _ ≤ (CR + B2 ^ 2) * h ^ 3 / e0 := div_le_div₀ (by positivity) hnum he0 hden
    _ = (CR + B2 ^ 2) / e0 * h ^ 3 := by ring

/-- `O(h^3)` interior Taylor comparison for `pcPP`:
`|pcPP F μ N (uc μ + x) h - (pcP0 F uc μ x + h^2 * pcP2 F uc μ x)| ≤ CP * h^3`. -/
lemma pcPP_taylor2_err {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) {r : ℕ} (hEK : EK F K 1 r)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (uc : Par → ℝ) (huc_cont : ContinuousOn uc K)
    (huc_eps : ∀ μ ∈ K, 0 < uc μ - 2 * η - ε ∧ uc μ + 2 * η + ε < F.L) :
    ∃ CP h0 : ℝ, 0 ≤ CP ∧ 0 < h0 ∧
      ∀ μ ∈ K, ∀ N : ℕ, F.step N ≤ h0 → ∀ x ∈ Icc (-2 * η - ε / 2) (2 * η + ε / 2),
        |pcPP F μ N (uc μ + x) (F.step N) - (pcP0 F uc μ x + F.step N ^ 2 * pcP2 F uc μ x)| ≤ CP * F.step N ^ 3 := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, 1, le_rfl, one_pos, fun _ h => h.elim⟩
  have hR6 : PrincipalReg F K 6 := principalReg_mono (EK.one_reg hEK).1 (by norm_num)
  have hP0_pos := pcP0_pos_on F hε hH uc huc_eps
  set I2e := Icc (-2 * η - ε / 2) (2 * η + ε / 2)
  have hI2e_ne : I2e.Nonempty := ⟨0, by constructor <;> linarith⟩
  have hG0c : ContinuousOn (fun p : Par × ℝ => F.G 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
    simpa only [iteratedDerivWithin_zero] using hR6.1.2 0 (by norm_num)
  have hG2c : ContinuousOn (fun p : Par × ℝ => F.G 2 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
    simpa only [iteratedDerivWithin_zero] using (EK.one_reg hEK).2.1.2 0 (by norm_num)
  have hP0_cont : ContinuousOn (fun p : Par × ℝ => pcP0 F uc p.1 p.2) (K ×ˢ I2e) := by
    unfold pcP0 E0
    have h1 : ContinuousOn (fun p : Par × ℝ => uc p.1 + p.2) (K ×ˢ I2e) :=
      (huc_cont.comp (continuousOn_fst (s := K ×ˢ I2e)) (fun p hp => hp.1)).add continuousOn_snd
    have hmap : ContinuousOn (fun p : Par × ℝ => (p.1, uc p.1 + p.2)) (K ×ˢ I2e) :=
      continuousOn_fst.prodMk h1
    exact ((h1.mul (continuousOn_const.sub h1)).mul (hG0c.comp hmap fun p hp =>
      ⟨hp.1, by linarith [(huc_eps p.1 hp.1).1, hp.2.1], by linarith [(huc_eps p.1 hp.1).2, hp.2.2]⟩)).sqrt
  obtain ⟨pmin, hpmin, hmin⟩ := (hK.prod isCompact_Icc).exists_isMinOn (hKne.prod hI2e_ne) hP0_cont
  set e0 : ℝ := pcP0 F uc pmin.1 pmin.2
  have he0 : 0 < e0 := hP0_pos pmin.1 hpmin.1 pmin.2 hpmin.2
  obtain ⟨MG2, hMG2⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hG2c
  set M2 : ℝ := max MG2 0
  obtain ⟨CR, hCR⟩ := hEK.rem
  set CR' : ℝ := max CR 0
  set Lsq : ℝ := F.L ^ 2
  set B2 : ℝ := Lsq * M2 / (2 * e0)
  have hL_pos : 0 < F.L := F.L_pos
  set Cdelta : ℝ := Lsq * (M2 + CR' * F.L)
  set h0 : ℝ := min (min 1 F.L) (min (Real.sqrt (e0 ^ 2 / (2 * (Cdelta + 1)))) (Real.sqrt (e0 / (4 * (B2 + 1)))))
  have hh0 : 0 < h0 := lt_min (lt_min one_pos F.L_pos) (lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
  set CP : ℝ := (Lsq * CR' + B2 ^ 2) / e0
  refine ⟨CP, h0, by positivity, hh0, fun μ hμ N hNh x hx => ?_⟩
  set h := F.step N
  have hh : 0 < h := FormalResearch.JB.stepSize_pos F.L_pos N
  have hh1 : h ≤ 1 := hNh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhL : h ≤ F.L := hNh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs_in : uc μ + x ∈ Icc 0 F.L :=
    ⟨by linarith [(huc_eps μ hμ).1, hx.1], by linarith [(huc_eps μ hμ).2, hx.2]⟩
  have hpcPP_eq : pcPP F μ N (uc μ + x) h = Real.sqrt ((uc μ + x) * (F.L - (uc μ + x)) * F.Gh μ h (uc μ + x)) := by
    unfold pcPP; simp only [h, hs_in.1, hs_in.2, and_self, ↓reduceIte]
  rw [hpcPP_eq]
  set P0 := pcP0 F uc μ x
  set P2 := pcP2 F uc μ x
  set s := uc μ + x
  have hP0_ge : e0 ≤ P0 := hmin (show (μ, x) ∈ K ×ˢ I2e from ⟨hμ, hx⟩)
  have hP0_pos' : 0 < P0 := lt_of_lt_of_le he0 hP0_ge
  have hsL_nn : 0 ≤ s * (F.L - s) := mul_nonneg hs_in.1 (sub_nonneg.mpr hs_in.2)
  have hsL_le : s * (F.L - s) ≤ Lsq := by dsimp only [Lsq]; nlinarith only [hs_in.1, hs_in.2]
  have hrem := (hCR μ hμ N s hs_in).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.mul_zero, pow_zero, one_mul,
    Nat.mul_one, show max (2 * 1 + 1) 2 = 3 from rfl] at hrem
  set r4 : ℝ := F.Gh μ h s - (F.G 0 μ s + h ^ 2 * F.G 2 μ s)
  have hr4 : |r4| ≤ CR' * h ^ 3 := hrem.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hG2_bd : |F.G 2 μ s| ≤ M2 := le_trans (by simpa [Real.norm_eq_abs] using hMG2 (μ, s) ⟨hμ, hs_in⟩) (le_max_left _ _)
  have hP0sq : P0 ^ 2 = s * (F.L - s) * F.G 0 μ s := by
    dsimp only [P0, pcP0]
    exact Real.sq_sqrt (Real.sqrt_pos.mp (hP0_pos μ hμ x hx)).le
  have h2P2 : 2 * P0 * P2 = s * (F.L - s) * F.G 2 μ s := by
    dsimp only [P2, pcP2]
    change 2 * P0 * (s * (F.L - s) * F.G 2 μ s / (2 * P0)) = _
    field_simp [hP0_pos'.ne']
  have hA_eq : s * (F.L - s) * F.Gh μ h s = P0 ^ 2 + 2 * P0 * (h ^ 2 * P2) + s * (F.L - s) * r4 := by
    dsimp only [r4]; linear_combination -hP0sq - h ^ 2 * h2P2
  rw [hA_eq]
  have hR_bd : |s * (F.L - s) * r4| ≤ Lsq * CR' * h ^ 3 := by
    rw [abs_mul, abs_of_nonneg hsL_nn]
    calc s * (F.L - s) * |r4| ≤ Lsq * (CR' * h ^ 3) := mul_le_mul hsL_le hr4 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hP2_bd : |P2| ≤ B2 := by
    dsimp only [P2, pcP2, B2]
    change |s * (F.L - s) * F.G 2 μ s / (2 * P0)| ≤ _
    rw [abs_div, abs_mul (s * (F.L - s)), abs_mul 2, abs_of_nonneg hsL_nn, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hP0_pos']
    calc s * (F.L - s) * |F.G 2 μ s| / (2 * P0) ≤ Lsq * M2 / (2 * P0) :=
          div_le_div_of_nonneg_right (mul_le_mul hsL_le hG2_bd (abs_nonneg _) (by positivity)) (by positivity)
      _ ≤ Lsq * M2 / (2 * e0) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hP0_ge])
  have hdel : |2 * P0 * (h ^ 2 * P2) + s * (F.L - s) * r4| ≤ e0 ^ 2 / 2 := by
    have e : 2 * P0 * (h ^ 2 * P2) + s * (F.L - s) * r4 = s * (F.L - s) * (h ^ 2 * F.G 2 μ s + r4) := by
      linear_combination h ^ 2 * h2P2
    rw [e, abs_mul, abs_of_nonneg hsL_nn]
    have h1 : |h ^ 2 * F.G 2 μ s + r4| ≤ (M2 + CR' * F.L) * h ^ 2 := by
      have hCR0 : 0 ≤ CR' := le_max_right CR 0
      have hr4' : |r4| ≤ CR' * F.L * h ^ 2 := by
        calc |r4| ≤ CR' * h ^ 3 := hr4
          _ = CR' * h * h ^ 2 := by ring
          _ ≤ CR' * F.L * h ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhL hCR0) (sq_nonneg h)
      calc _ ≤ |h ^ 2 * F.G 2 μ s| + |r4| := abs_add_le _ _
        _ = h ^ 2 * |F.G 2 μ s| + |r4| := by rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
        _ ≤ h ^ 2 * M2 + CR' * F.L * h ^ 2 := add_le_add (mul_le_mul_of_nonneg_left hG2_bd (sq_nonneg _)) hr4'
        _ = _ := by ring
    have hsq1 : h ^ 2 ≤ e0 ^ 2 / (2 * (Cdelta + 1)) := by
      have hle := hNh.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc h ^ 2 ≤ (Real.sqrt (e0 ^ 2 / (2 * (Cdelta + 1)))) ^ 2 := pow_le_pow_left₀ hh.le hle 2
        _ = e0 ^ 2 / (2 * (Cdelta + 1)) := Real.sq_sqrt (by positivity)
    have hCd : Cdelta * h ^ 2 ≤ e0 ^ 2 / 2 := by
      have hpos : (0 : ℝ) < 2 * (Cdelta + 1) := by positivity
      have h2 := (le_div_iff₀ hpos).mp hsq1
      nlinarith only [h2, sq_nonneg h]
    calc s * (F.L - s) * |h ^ 2 * F.G 2 μ s + r4| ≤ Lsq * ((M2 + CR' * F.L) * h ^ 2) :=
          mul_le_mul hsL_le h1 (abs_nonneg _) (by positivity)
      _ = Cdelta * h ^ 2 := by dsimp only [Cdelta]; ring
      _ ≤ e0 ^ 2 / 2 := hCd
  have hhP2 : |h ^ 2 * P2| ≤ e0 / 4 := by
    have hsq2 : h ^ 2 ≤ e0 / (4 * (B2 + 1)) := by
      have hle := hNh.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc h ^ 2 ≤ (Real.sqrt (e0 / (4 * (B2 + 1)))) ^ 2 := pow_le_pow_left₀ hh.le hle 2
        _ = e0 / (4 * (B2 + 1)) := Real.sq_sqrt (by positivity)
    have hpos : (0 : ℝ) < 4 * (B2 + 1) := by positivity
    have h2 := (le_div_iff₀ hpos).mp hsq2
    rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
    calc h ^ 2 * |P2| ≤ h ^ 2 * B2 := mul_le_mul_of_nonneg_left hP2_bd (sq_nonneg _)
      _ ≤ e0 / 4 := by nlinarith only [h2, sq_nonneg h]
  exact sqrt_taylor2_bound he0 hP0_ge (by positivity) (by positivity) hP2_bd hR_bd hh.le hh1 hdel hhP2

/-! ### Section 3: Uniform PC model bounds (`pc_model_uniform`) -/

set_option maxHeartbeats 600000 in
/-- **Uniform PC model bounds on `K × [-δ₂, δ₂] × [-2η, 2η]`**:
packages all model-level estimates (`g0PC` bounds & Lipschitz, `pcPiP`/`pcPiM` bounds,
`Fcas_model - (-1) = O(h²)`, `defect1_model = O(h³)`, `defect0_model = h² A₂ + O(h³)` with
`|A₂| ≤ C_A2_rho (|ζ² - 4 μ₀| + |ζ|)`) for clean consumption by `pc_lattice_defect`. -/
theorem pc_model_uniform {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) {r : ℕ} (hEK : EK F K 1 r)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (D : SoftPCCoordC6Data F K η uc) :
    ∃ (δ2 εc Cmu2 Bg0 gm Lg Bp δp Ccas_m δcas Cdef1_m δdef1 Cdef0_rem δdef0 C_A2_rho : ℝ)
      (mu2 : Par → ℝ → ℝ),
      0 < δ2 ∧ δ2 ≤ D.δ0 ∧ δ2 ≤ 1 / (4 * D.Cmu0 * D.dp ^ 2) ∧ 0 < εc ∧ εc ≤ D.ε / 2 ∧ 0 ≤ Cmu2 ∧ 0 ≤ Bg0 ∧ 0 < gm ∧ 0 ≤ Lg ∧
      0 < δp ∧ 0 < δcas ∧ 0 < δdef1 ∧ 0 < δdef0 ∧ 0 ≤ C_A2_rho ∧
      (∀ μ ∈ K, ∀ α, |α| ≤ δ2 → |mu2 μ α| ≤ Cmu2) ∧
      ContinuousOn (fun p : Par × ℝ => mu2 p.1 p.2) (K ×ˢ Icc (-δ2) δ2) ∧
      (let g0PC := fun μ α x => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x
       let ppM := fun μ x h => pcP0 F uc μ x + h ^ 2 * pcP2 F uc μ x
       let qqM := fun μ α x h => pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x + h ^ 2 * pcQ2 F uc μ x
       let μhM := fun μ α h => D.mu0 μ α + h ^ 2 * mu2 μ α
       (∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, ∀ x ∈ Icc (-2 * η - εc) (2 * η + εc), gm ≤ g0PC μ α x ∧ g0PC μ α x ≤ Bg0) ∧
       (∀ μ ∈ K, ∀ α, |α| ≤ δ2 → ∀ x y, |x| ≤ 2 * η → |y| ≤ 2 * η → |g0PC μ α x - g0PC μ α y| ≤ Lg * |x - y|) ∧
       (∀ μ ∈ K, ∀ x, |x| ≤ 2 * η → ContinuousOn (fun α => g0PC μ α x) {α | |α| ≤ δ2}) ∧
       (∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, ∀ x ∈ Icc (-2 * η - εc) (2 * η + εc), ∀ h : ℝ, |h| < δp → ∀ i j : Fin 2,
         |pcPiP (D.zeta μ α) (μhM μ α) x h i j| ≤ Bp ∧ |pcPiM (D.zeta μ α) (μhM μ α) x h i j| ≤ Bp) ∧
       (∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, ∀ x ∈ Icc (-2 * η - εc) (2 * η + εc), ∀ h : ℝ, |h| < δcas →
         |Fcas (ppM μ) (fun u _ => g0PC μ α u) (fun _ _ => 0) (pcPiM (D.zeta μ α) (μhM μ α)) x h - (-1)| ≤ Ccas_m * |h| ^ 2) ∧
       (∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, ∀ x ∈ Icc (-2 * η) (2 * η), ∀ h : ℝ, |h| < δdef1 →
         |defectRow (ppM μ) (qqM μ α) (fun u _ => g0PC μ α u) (fun _ _ => 0)
           (pcPiP (D.zeta μ α) (μhM μ α)) (pcPiM (D.zeta μ α) (μhM μ α)) x h 1| ≤ Cdef1_m * |h| ^ 3) ∧
       (∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, ∀ x ∈ Icc (-2 * η) (2 * η), ∀ h : ℝ, |h| < δdef0 →
         |defectRow (ppM μ) (qqM μ α) (fun u _ => g0PC μ α u) (fun _ _ => 0)
           (pcPiP (D.zeta μ α) (μhM μ α)) (pcPiM (D.zeta μ α) (μhM μ α)) x h 0| ≤
           C_A2_rho * (|D.zeta μ α x ^ 2 - 4 * D.mu0 μ α| + |D.zeta μ α x|) * h ^ 2 + Cdef0_rem * |h| ^ 3)) := by
  have hdp : 0 < D.dp := lt_of_lt_of_le D.hdm D.hdmp
  have hCmu0 : 0 < D.Cmu0 := lt_of_lt_of_le D.hcmu0 D.hCmu0
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨min D.δ0 (1 / (4 * D.Cmu0 * D.dp ^ 2)), D.ε / 2, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, fun _ _ => 0,
      lt_min D.hδ0 (by positivity), min_le_left _ _, min_le_right _ _, half_pos D.hε, le_rfl, le_rfl, zero_le_one, one_pos, le_rfl, one_pos, one_pos, one_pos, one_pos, le_rfl,
      fun _ h => h.elim, by simp, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim,
      fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  have hR6 : PrincipalReg F K 6 := principalReg_mono (EK.one_reg hEK).1 (by norm_num)
  have hR2 : PrincipalReg F K 2 := principalReg_mono hR6 (by norm_num)
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  obtain ⟨δ1, Rz, Cmu1, Cmu2, CB1, mu2, B1hat,
      hδ1, hδ1_le, hRz_eq, hRz, _, _, _, hCmu2, hCB1,
      _, hmu2_bd, hB1_bd, hmu2_cont, _, hcancel⟩ :=
    exists_pc_mu2_B1hat F hK hH hEK hη uc huc_spec D
  set δ2 : ℝ := min (min δ1 (Rz / (2 * D.cZ))) (1 / (4 * D.Cmu0 * D.dp ^ 2))
  have hδ2 : 0 < δ2 := lt_min (lt_min hδ1 (by have := D.hcZ; positivity)) (by positivity)
  have hδ2_le1 : δ2 ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2_cZ : D.cZ * δ2 ≤ Rz / 2 := by
    have h1 : δ2 ≤ Rz / (2 * D.cZ) := (min_le_left _ _).trans (min_le_right _ _)
    have := D.hcZ; rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hδ2_le0 : δ2 ≤ D.δ0 := hδ2_le1.trans hδ1_le
  have hδ2_μ : δ2 ≤ 1 / (4 * D.Cmu0 * D.dp ^ 2) := min_le_right _ _
  set Cmu2' : ℝ := D.Cmu0 * δ2
  have hCmu2'_dp : Cmu2' * (2 * D.dp) ^ 2 ≤ 1 := by
    have h1 := hδ2_μ
    rw [le_div_iff₀ (by positivity)] at h1; dsimp only [Cmu2']; linarith
  have hmu0_bd2 : ∀ μ ∈ K, ∀ α, |α| ≤ δ2 → |D.mu0 μ α| ≤ Cmu2' := by
    intro μ hμ α hα
    rcases eq_or_ne α 0 with rfl | hα0
    · rw [D.mu0_zero μ hμ, abs_zero]; positivity
    have hcd := (D.mu0_deriv μ hμ).1
    have hdiff : ∀ t : ℝ, DifferentiableAt ℝ (D.mu0 μ) t := fun t => hcd.differentiable one_ne_zero t
    rcases lt_or_gt_of_ne hα0 with hneg | hpos
    · obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (D.mu0 μ) hneg (hcd.continuous.continuousOn)
        (fun t _ => (hdiff t).differentiableWithinAt)
      rw [D.mu0_zero μ hμ, zero_sub, zero_sub, neg_div_neg_eq] at hEq
      have hd := D.mu0_slope μ hμ ξ (abs_le.mpr ⟨by linarith [(abs_le.mp hα).1, hξ.1, hδ2_le0], by linarith [hξ.2, D.hδ0]⟩)
      have heq' : D.mu0 μ α = deriv (D.mu0 μ) ξ * α := ((eq_div_iff hα0).mp hEq).symm
      rw [heq', abs_mul, abs_of_pos (lt_of_lt_of_le D.hcmu0 hd.1)]
      exact mul_le_mul hd.2 hα (abs_nonneg _) hCmu0.le
    · obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (D.mu0 μ) hpos (hcd.continuous.continuousOn)
        (fun t _ => (hdiff t).differentiableWithinAt)
      rw [D.mu0_zero μ hμ, sub_zero, sub_zero] at hEq
      have hd := D.mu0_slope μ hμ ξ (abs_le.mpr ⟨by linarith [hξ.1, D.hδ0], by linarith [(abs_le.mp hα).2, hξ.2, hδ2_le0]⟩)
      have heq' : D.mu0 μ α = deriv (D.mu0 μ) ξ * α := ((eq_div_iff hα0).mp hEq).symm
      rw [heq', abs_mul, abs_of_pos (lt_of_lt_of_le D.hcmu0 hd.1)]
      exact mul_le_mul hd.2 hα (abs_nonneg _) hCmu0.le
  set KP2 := K ×ˢ Icc (-δ2) δ2
  have hsub21 : KP2 ⊆ K ×ˢ Icc (-δ1) δ1 := prod_mono Subset.rfl (Icc_subset_Icc (by linarith) hδ2_le1)
  have hsub20 : KP2 ⊆ K ×ˢ Icc (-D.δ0) D.δ0 := prod_mono Subset.rfl (Icc_subset_Icc (by linarith) hδ2_le0)
  have hKP2_comp : IsCompact KP2 := hK.prod isCompact_Icc
  have hζ_jet2 := D.zeta_jet.mono_set hsub20
  obtain ⟨ε1, hε1, hε1_le, hζ_d_thick⟩ := exists_thick_collar_deriv hK hη D.hε D.hdm D.hdmp hζ_jet2
    (fun μ hμ α hα x hx => D.zeta_deriv μ hμ α ((abs_le.mpr hα).trans hδ2_le0) x (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩))
  set η' : ℝ := η + ε1 / 2
  set ε' : ℝ := D.ε - ε1
  have hη' : 0 < η' := by dsimp only [η']; linarith
  have hε' : 0 < ε' := by dsimp only [ε']; linarith [D.hε]
  have hE_eq : Icc (-2 * η' - ε') (2 * η' + ε') = Icc (-2 * η - D.ε) (2 * η + D.ε) := by
    congr 1 <;> dsimp only [η', ε'] <;> ring
  have hI2e_eq : Icc (-2 * η') (2 * η') = Icc (-2 * η - ε1) (2 * η + ε1) := by
    congr 1 <;> dsimp only [η'] <;> ring
  have huc_eps' : ∀ μ ∈ K, 0 < uc μ - 2 * η' - ε' ∧ uc μ + 2 * η' + ε' < F.L := fun μ hμ => by
    dsimp only [η', ε']; constructor <;> linarith [(D.uc_eps μ hμ).1, (D.uc_eps μ hμ).2]
  have hζ_jet2' : JetFam KP2 (Icc (-2 * η' - ε') (2 * η' + ε')) 6 (fun p => D.zeta p.1 p.2) := by
    rw [hE_eq]; exact hζ_jet2
  obtain ⟨hV0_J5, hG0_J5, hV0_pos⟩ := pcV0bar_pcG0_jetFam F hη' hε' (by linarith [D.hdm] : 0 < D.dm / 2)
    hH hR6 uc huc_cont huc_eps' hζ_jet2'
    (fun μ hμ α hα x hx => hζ_d_thick μ hμ α hα x (by rwa [← hI2e_eq]))
    (D.mu0_cont.mono hsub20)
    (fun μ hμ α hα => (le_abs_self _).trans (hmu0_bd2 μ hμ α (abs_le.mpr hα))) hCmu2'_dp
  set I2 := Icc (-2 * η) (2 * η)
  set I2e := Icc (-2 * η') (2 * η')
  set I2m := Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)
  have hI2_lt : -2 * η < 2 * η := by linarith
  have hI2e_lt : -2 * η' < 2 * η' := by linarith
  have hI2m_lt : -2 * η - ε1 / 2 < 2 * η + ε1 / 2 := by linarith
  have hI2_sub_I2m : I2 ⊆ I2m := Icc_subset_Icc (by linarith) (by linarith)
  have hI2m_sub_I2e : I2m ⊆ I2e := Icc_subset_Icc (by dsimp only [η']; linarith) (by dsimp only [η']; linarith)
  have hI2_sub_I2e : I2 ⊆ I2e := hI2_sub_I2m.trans hI2m_sub_I2e
  set g0PC : Par → ℝ → ℝ → ℝ := fun μ α x => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x
  -- `g0PC` bounds and Lipschitz
  have hg0_pos_on : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, ∀ x ∈ I2e, 0 < g0PC μ α x := fun μ hμ α hα x hx =>
    Real.sqrt_pos.mpr (one_div_pos.mpr (hV0_pos μ hμ α hα x hx))
  have hKP2_ne : KP2.Nonempty := hKne.prod ⟨0, by constructor <;> linarith⟩
  have hI2e_ne : I2e.Nonempty := ⟨0, by constructor <;> linarith⟩
  obtain ⟨wmin, hwmin, hmin_g0⟩ := (hKP2_comp.prod isCompact_Icc).exists_isMinOn (hKP2_ne.prod hI2e_ne) hG0_J5.cont
  set gm : ℝ := g0PC wmin.1.1 wmin.1.2 wmin.2
  have hgm_pos : 0 < gm := hg0_pos_on wmin.1.1 hwmin.1.1 wmin.1.2 hwmin.1.2 wmin.2 hwmin.2
  obtain ⟨Mg0, hMg0⟩ := (hKP2_comp.prod isCompact_Icc).exists_bound_of_continuousOn hG0_J5.cont
  set Bg0 : ℝ := max Mg0 0
  have hg0_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2, ∀ x ∈ I2e, gm ≤ g0PC μ α x ∧ g0PC μ α x ≤ Bg0 := fun μ hμ α hα x hx =>
    ⟨hmin_g0 (show ((μ, α), x) ∈ KP2 ×ˢ I2e from ⟨⟨hμ, hα⟩, hx⟩), by
      have h1 := hMg0 ((μ, α), x) ⟨⟨hμ, hα⟩, hx⟩
      rw [Real.norm_of_nonneg (hg0_pos_on μ hμ α hα x hx).le] at h1
      exact h1.trans (le_max_left _ _)⟩
  obtain ⟨Mdg0, hMdg0⟩ := (hKP2_comp.prod isCompact_Icc).exists_bound_of_continuousOn (hG0_J5.2 1 (by omega))
  set Lg : ℝ := max Mdg0 0
  have hg0_lip : ∀ μ ∈ K, ∀ α, |α| ≤ δ2 → ∀ x y, |x| ≤ 2 * η → |y| ≤ 2 * η → |g0PC μ α x - g0PC μ α y| ≤ Lg * |x - y| := by
    intro μ hμ α hα x y hx hy
    wlog hle : x ≤ y generalizing x y
    · have := this y x hy hx (le_of_not_ge hle)
      rwa [abs_sub_comm y x, abs_sub_comm (g0PC μ α y) (g0PC μ α x)] at this
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    have hxI : x ∈ I2e := hI2_sub_I2e ⟨by linarith [(abs_le.mp hx).1], (abs_le.mp hx).2⟩
    have hyI : y ∈ I2e := hI2_sub_I2e ⟨by linarith [(abs_le.mp hy).1], (abs_le.mp hy).2⟩
    have hcd := (hG0_J5.1 (μ, α) ⟨hμ, abs_le.mp hα⟩).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 5)
    have hdiff : ∀ t ∈ Ioo x y, DifferentiableAt ℝ (g0PC μ α) t := fun t ht =>
      (hcd.contDiffAt (Icc_mem_nhds (by dsimp only [η']; linarith [ht.1, (abs_le.mp hx).1])
        (by dsimp only [η']; linarith [ht.2, (abs_le.mp hy).2]))).differentiableAt (by simp)
    obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (g0PC μ α) hlt
      (hcd.continuousOn.mono (Icc_subset_Icc hxI.1 hyI.2)) (fun t ht => (hdiff t ht).differentiableWithinAt)
    have hsub : 0 < y - x := sub_pos.mpr hlt
    have heq' : g0PC μ α y - g0PC μ α x = deriv (g0PC μ α) ξ * (y - x) := ((eq_div_iff hsub.ne').mp hEq).symm
    have hξI : ξ ∈ Ioo (-2 * η') (2 * η') :=
      ⟨by dsimp only [η']; linarith [hξ.1, (abs_le.mp hx).1], by dsimp only [η']; linarith [hξ.2, (abs_le.mp hy).2]⟩
    have hdb : |deriv (g0PC μ α) ξ| ≤ Lg := by
      have h1 := hMdg0 ((μ, α), ξ) ⟨⟨hμ, abs_le.mp hα⟩, hξI.1.le, hξI.2.le⟩
      rw [Real.norm_eq_abs, iteratedDerivWithin_eq_iterate_deriv_of_mem_Ioo 1 hξI, Function.iterate_one] at h1
      exact h1.trans (le_max_left _ _)
    rw [abs_sub_comm (g0PC μ α x) (g0PC μ α y), heq', abs_mul, abs_of_pos hsub, abs_sub_comm x y, abs_of_pos hsub]
    exact mul_le_mul_of_nonneg_right hdb hsub.le
  -- `BSB` bounds on `I2m ⊂ Ioo (-2η') (2η')` via `bsb_of_jetFam`
  have hI2e_u : UniqueDiffOn ℝ I2e := uniqueDiffOn_Icc hI2e_lt
  have hI2m_u : UniqueDiffOn ℝ I2m := uniqueDiffOn_Icc hI2m_lt
  have hmem_e : ∀ μ ∈ K, ∀ x ∈ I2e, uc μ + x ∈ Ioo 0 F.L := fun μ hμ x hx =>
    ⟨by linarith [(huc_eps' μ hμ).1, hx.1], by linarith [(huc_eps' μ hμ).2, hx.2]⟩
  have hP0_pos_e := pcP0_pos_on F hε' hH uc huc_eps'
  have hP0_Je : JetFam KP2 I2e 3 (fun p => pcP0 F uc p.1) := by
    have hG0s : JetFam KP2 I2e 3 (fun p x => F.G 0 p.1 (uc p.1 + x)) :=
      JetFam.shift_uc F.L_pos hI2e_lt 3 huc_cont
        ⟨fun μ hμ => (hR6.1.1 μ hμ).of_le (by norm_num), fun j hj => hR6.1.2 j (by omega)⟩ hmem_e
    have huc_J : JetFam KP2 I2e 3 (fun p x => uc p.1 + x) :=
      ((JetFam.const hI2e_u (huc_cont.comp (continuousOn_fst (s := KP2)) (fun p hp => hp.1)) 3).add hI2e_u (JetFam.id hI2e_u 3)).congr
        fun _ _ _ _ => rfl
    have hLsub_J : JetFam KP2 I2e 3 (fun p x => F.L - (uc p.1 + x)) :=
      ((JetFam.const hI2e_u continuousOn_const 3 (c := fun _ => F.L)).sub hI2e_u huc_J).congr fun _ _ _ _ => rfl
    have hE0_J : JetFam KP2 I2e 3 (fun p x => E0 F.L (F.G 0 p.1) (uc p.1 + x)) :=
      ((huc_J.mul hI2e_u 3 hLsub_J).mul hI2e_u 3 hG0s).congr fun _ _ _ _ => by unfold E0; ring
    have hW : IsOpen {v : Fin 1 → ℝ | 0 < v 0} := isOpen_lt continuous_const (continuous_apply 0)
    have hΘ : ContDiffOn ℝ 3 (fun v : Fin 1 → ℝ => Real.sqrt (v 0)) {v : Fin 1 → ℝ | 0 < v 0} :=
      ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn).sqrt (fun v hv => ne_of_gt hv)
    let φE0 : Fin 1 → (Par × ℝ) → ℝ → ℝ := fun _ p x => E0 F.L (F.G 0 p.1) (uc p.1 + x)
    exact (JetFam.comp hI2e_u 3 hW hΘ (φ := φE0) (fun _ => hE0_J)
      (fun p hp x hx => Real.sqrt_pos.mp (hP0_pos_e p.1 hp.1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩))).congr
      fun _ _ _ _ => rfl
  have hG2_Je : JetFam KP2 I2e 3 (fun p x => F.G 2 p.1 (uc p.1 + x)) :=
    JetFam.shift_uc F.L_pos hI2e_lt 3 huc_cont
      ⟨fun μ hμ => ((EK.one_reg hEK).2.1.1 μ hμ).of_le (by norm_num),
       fun j hj => (EK.one_reg hEK).2.1.2 j (by omega)⟩ hmem_e
  have hB2_Je : JetFam KP2 I2e 3 (fun p x => F.B 2 p.1 (uc p.1 + x)) :=
    JetFam.shift_uc F.L_pos hI2e_lt 3 huc_cont
      ⟨fun μ hμ => ((EK.one_reg hEK).2.2.1 μ hμ).of_le (by norm_num),
       fun j hj => (EK.one_reg hEK).2.2.2 j (by omega)⟩ hmem_e
  have hQ2_Je : JetFam KP2 I2e 3 (fun p => pcQ2 F uc p.1) := hB2_Je.neg
  have hP2_Je : JetFam KP2 I2e 3 (fun p => pcP2 F uc p.1) := by
    have huc_J : JetFam KP2 I2e 3 (fun p x => uc p.1 + x) :=
      ((JetFam.const hI2e_u (huc_cont.comp (continuousOn_fst (s := KP2)) (fun p hp => hp.1)) 3).add hI2e_u (JetFam.id hI2e_u 3)).congr
        fun _ _ _ _ => rfl
    have hLsub_J : JetFam KP2 I2e 3 (fun p x => F.L - (uc p.1 + x)) :=
      ((JetFam.const hI2e_u continuousOn_const 3 (c := fun _ => F.L)).sub hI2e_u huc_J).congr fun _ _ _ _ => rfl
    have hnum := (huc_J.mul hI2e_u 3 hLsub_J).mul hI2e_u 3 hG2_Je
    have hW : IsOpen {v : Fin 1 → ℝ | 0 < v 0} := isOpen_lt continuous_const (continuous_apply 0)
    have hΘ : ContDiffOn ℝ 3 (fun v : Fin 1 → ℝ => (2 * v 0)⁻¹) {v : Fin 1 → ℝ | 0 < v 0} :=
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)).contDiffOn.inv (fun v hv => by
        change 0 < v 0 at hv; linarith)
    let φP0 : Fin 1 → (Par × ℝ) → ℝ → ℝ := fun _ p x => pcP0 F uc p.1 x
    have hinv := JetFam.comp hI2e_u 3 hW hΘ (φ := φP0) (fun _ => hP0_Je)
      (fun p hp x hx => hP0_pos_e p.1 hp.1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    exact (hnum.mul hI2e_u 3 hinv).congr fun _ _ _ _ => by dsimp only [φP0]; unfold pcP2; ring
  have hI2m_nhds : ∀ x ∈ I2m, I2e ∈ 𝓝 x := fun x hx =>
    Icc_mem_nhds (by dsimp only [η']; linarith [hx.1]) (by dsimp only [η']; linarith [hx.2])
  have hBSB_ex : ∃ B : ℝ, 0 ≤ B ∧ ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2,
      BSB I2m 4 B (D.zeta μ α) ∧ BSB I2m 3 B (g0PC μ α) ∧
      BSB I2m 3 B (pcP0 F uc μ) ∧ BSB I2m 3 B (pcP2 F uc μ) ∧ BSB I2m 3 B (pcQ2 F uc μ) := by
    have hζ_Jm : JetFam KP2 I2m 4 (fun p => D.zeta p.1 p.2) :=
      (hζ_jet2'.mono_order (by omega)).restrict (uniqueDiffOn_Icc (by linarith)) hI2m_u
        (Icc_subset_Icc (by dsimp only [η']; linarith) (by dsimp only [η']; linarith))
    have hG0_Jm : JetFam KP2 I2m 3 (fun p => g0PC p.1 p.2) :=
      (hG0_J5.mono_order (by omega)).restrict hI2e_u hI2m_u hI2m_sub_I2e
    obtain ⟨Bζ, hBζ0, hBζ⟩ := bsb_of_jetFam hKP2_comp hI2m_lt hζ_Jm (fun p hp x hx =>
      ((hζ_jet2'.1 p hp).of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 6)).contDiffAt
        (Icc_mem_nhds (by dsimp only [η']; linarith [hx.1]) (by dsimp only [η']; linarith [hx.2])))
    obtain ⟨Bg, _, hBg⟩ := bsb_of_jetFam hKP2_comp hI2m_lt hG0_Jm (fun p hp x hx =>
      ((hG0_J5.1 p hp).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 5)).contDiffAt (hI2m_nhds x hx))
    obtain ⟨BP0, _, hBP0_b⟩ := bsb_of_jetFam hKP2_comp hI2m_lt (hP0_Je.restrict hI2e_u hI2m_u hI2m_sub_I2e)
      (fun p hp x hx => (hP0_Je.1 p hp).contDiffAt (hI2m_nhds x hx))
    obtain ⟨BP2, _, hBP2_b⟩ := bsb_of_jetFam hKP2_comp hI2m_lt (hP2_Je.restrict hI2e_u hI2m_u hI2m_sub_I2e)
      (fun p hp x hx => (hP2_Je.1 p hp).contDiffAt (hI2m_nhds x hx))
    obtain ⟨BQ2, _, hBQ2_b⟩ := bsb_of_jetFam hKP2_comp hI2m_lt (hQ2_Je.restrict hI2e_u hI2m_u hI2m_sub_I2e)
      (fun p hp x hx => (hQ2_Je.1 p hp).contDiffAt (hI2m_nhds x hx))
    set B := max (max Bζ Bg) (max BP0 (max BP2 BQ2))
    have monoB : ∀ {N : ℕ} {B1 : ℝ} {f : ℝ → ℝ}, BSB I2m N B1 f → B1 ≤ B → BSB I2m N B f :=
      fun h hle => ⟨h.1, fun i hi x hx => (h.2 i hi x hx).trans hle⟩
    refine ⟨B, le_trans hBζ0 ((le_max_left _ _).trans (le_max_left _ _)), fun μ hμ α hα =>
      ⟨monoB (hBζ (μ, α) ⟨hμ, hα⟩) ((le_max_left _ _).trans (le_max_left _ _)),
       monoB (hBg (μ, α) ⟨hμ, hα⟩) ((le_max_right _ _).trans (le_max_left _ _)),
       monoB (hBP0_b (μ, α) ⟨hμ, hα⟩) ((le_max_left _ _).trans (le_max_right _ _)),
       monoB (hBP2_b (μ, α) ⟨hμ, hα⟩) (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
       monoB (hBQ2_b (μ, α) ⟨hμ, hα⟩) (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩⟩
  obtain ⟨B, hB0, hBSB⟩ := hBSB_ex
  -- Model `PAF S 3` on `S = KP2 × I2`
  set S : Set ((Par × ℝ) × ℝ) := KP2 ×ˢ I2
  have hS_comp : IsCompact S := hKP2_comp.prod isCompact_Icc
  let ppM : ((Par × ℝ) × ℝ) → ℝ → ℝ → ℝ := fun w x h => pcP0 F uc w.1.1 x + h ^ 2 * pcP2 F uc w.1.1 x
  let qqM : ((Par × ℝ) × ℝ) → ℝ → ℝ → ℝ := fun w x h =>
    pcLanger0 (pcP0 F uc w.1.1) (D.zeta w.1.1 w.1.2) (D.mu0 w.1.1 w.1.2) x + h ^ 2 * pcQ2 F uc w.1.1 x
  let μhM : ((Par × ℝ) × ℝ) → ℝ → ℝ := fun w h => D.mu0 w.1.1 w.1.2 + h ^ 2 * mu2 w.1.1 w.1.2
  have hμ_paf : PAF S 3 μhM :=
    PAF.of_three (fun w => D.mu0 w.1.1 w.1.2) (fun _ => 0) (fun w => mu2 w.1.1 w.1.2)
      (C := max D.Cmu Cmu2) (fun w hw => ⟨(D.mu0_bd w.1.1 hw.1.1 w.1.2 ((abs_le.mpr hw.1.2).trans hδ2_le0)).trans (le_max_left _ _),
        by simp [le_trans D.hCmu (le_max_left _ _)],
        (hmu2_bd w.1.1 hw.1.1 w.1.2 ((abs_le.mpr hw.1.2).trans hδ2_le1)).trans (le_max_right _ _)⟩)
      0 1 one_pos (fun _ _ _ _ => by dsimp only [μhM]; simp)
  have hh2_paf : PAF S 3 (fun _ h => h ^ 2) :=
    PAF.of_three (fun _ => 0) (fun _ => 0) (fun _ => 1) (C := 1) (fun _ _ => by norm_num) 0 1 one_pos
      (fun _ _ _ _ => by simp)
  have hpp_sh : ∀ c : ℝ, PAF S 3 (fun w h => ppM w (w.2 + c * h) h) := fun c => by
    have h0 := PAF.shift (S := S) (L := -2 * η - ε1 / 2) (R := 2 * η + ε1 / 2) (a' := -2 * η) (b' := 2 * η)
      (by linarith) (by linarith) hB0 (fun w => pcP0 F uc w.1.1) Prod.snd
      (fun w hw => (hBSB w.1.1 hw.1.1 w.1.2 hw.1.2).2.2.1) (fun _ hw => hw.2) c
    have h2 := PAF.shift (S := S) (L := -2 * η - ε1 / 2) (R := 2 * η + ε1 / 2) (a' := -2 * η) (b' := 2 * η)
      (by linarith) (by linarith) hB0 (fun w => pcP2 F uc w.1.1) Prod.snd
      (fun w hw => (hBSB w.1.1 hw.1.1 w.1.2 hw.1.2).2.2.2.1) (fun _ hw => hw.2) c
    exact (h0.add (hh2_paf.mul h2)).congr fun _ _ _ => rfl
  have hqq_paf : PAF S 3 (fun w h => qqM w w.2 h) := by
    have hq0_cont : ContinuousOn (fun w : (Par × ℝ) × ℝ =>
        pcLanger0 (pcP0 F uc w.1.1) (D.zeta w.1.1 w.1.2) (D.mu0 w.1.1 w.1.2) w.2) S := by
      have hB0c : ContinuousOn (fun p : Par × ℝ => F.B 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
        simpa only [iteratedDerivWithin_zero] using hR6.2.2 0 (by norm_num)
      have hhi_cont := continuousOn_bandHi_of_uc F hR2 uc huc_cont huc_spec
      have hrew : ∀ w ∈ S, pcLanger0 (pcP0 F uc w.1.1) (D.zeta w.1.1 w.1.2) (D.mu0 w.1.1 w.1.2) w.2 =
          F.bandHi w.1.1 - w.1.2 - F.B 0 w.1.1 (uc w.1.1 + w.2) := fun w hw =>
        D.disp w.1.1 hw.1.1 w.1.2 (Icc_subset_Icc (by linarith) hδ2_le0 hw.1.2) w.2 hw.2
      refine ContinuousOn.congr ?_ hrew
      have h1 : ContinuousOn (fun w : (Par × ℝ) × ℝ => F.bandHi w.1.1) S :=
        hhi_cont.comp ((continuous_fst.comp continuous_fst).continuousOn (s := S)) (fun w hw => hw.1.1)
      have h2 : ContinuousOn (fun w : (Par × ℝ) × ℝ => w.1.2) S := (continuous_snd.comp continuous_fst).continuousOn
      have h3 : ContinuousOn (fun w : (Par × ℝ) × ℝ => F.B 0 w.1.1 (uc w.1.1 + w.2)) S := by
        have hmap : ContinuousOn (fun w : (Par × ℝ) × ℝ => (w.1.1, uc w.1.1 + w.2)) S :=
          (continuous_fst.comp continuous_fst).continuousOn.prodMk
            ((huc_cont.comp ((continuous_fst.comp continuous_fst).continuousOn (s := S)) (fun w hw => hw.1.1)).add continuousOn_snd)
        exact hB0c.comp hmap fun w hw => ⟨hw.1.1, by linarith [(D.uc_eps w.1.1 hw.1.1).1, hw.2.1],
          by linarith [(D.uc_eps w.1.1 hw.1.1).2, hw.2.2]⟩
      exact (h1.sub h2).sub h3
    obtain ⟨Mq0, hMq0⟩ := hS_comp.exists_bound_of_continuousOn hq0_cont
    have hq0_paf : PAF S 3 (fun w _ => pcLanger0 (pcP0 F uc w.1.1) (D.zeta w.1.1 w.1.2) (D.mu0 w.1.1 w.1.2) w.2) :=
      PAF.of_three (fun w => pcLanger0 (pcP0 F uc w.1.1) (D.zeta w.1.1 w.1.2) (D.mu0 w.1.1 w.1.2) w.2)
        (fun _ => 0) (fun _ => 0) (C := max Mq0 0)
        (fun w hw => ⟨le_trans (by simpa [Real.norm_eq_abs] using hMq0 w hw) (le_max_left _ _),
          by simp [le_max_right Mq0 0], by simp [le_max_right Mq0 0]⟩)
        0 1 one_pos (fun _ _ _ _ => by simp)
    have hq2_paf : PAF S 3 (fun w _ => pcQ2 F uc w.1.1 w.2) :=
      (PAF.shift (S := S) (L := -2 * η - ε1 / 2) (R := 2 * η + ε1 / 2) (a' := -2 * η) (b' := 2 * η)
        (by linarith) (by linarith) hB0 (fun w => pcQ2 F uc w.1.1) Prod.snd
        (fun w hw => (hBSB w.1.1 hw.1.1 w.1.2 hw.1.2).2.2.2.2) (fun _ hw => hw.2) 0).congr
        fun _ _ _ => by simp
    exact (hq0_paf.add (hh2_paf.mul hq2_paf)).congr fun _ _ _ => rfl
  obtain ⟨hdef_paf, -, -, -, -, -⟩ := pc_model_family_facts
    (S := S) (L := -2 * η - ε1 / 2) (R := 2 * η + ε1 / 2) (a' := -2 * η) (b' := 2 * η) (B := B)
    (by linarith) (by linarith) hB0
    (fun w => D.zeta w.1.1 w.1.2) (fun w => g0PC w.1.1 w.1.2) μhM ppM qqM Prod.snd
    (fun w hw => (hBSB w.1.1 hw.1.1 w.1.2 hw.1.2).1)
    (fun w hw => (hBSB w.1.1 hw.1.1 w.1.2 hw.1.2).2.1)
    hμ_paf
    ((hpp_sh (1 / 2)).congr fun _ _ _ => by ring_nf)
    ((hpp_sh (-1 / 2)).congr fun _ _ _ => by ring_nf)
    ((hpp_sh 0).congr fun _ _ _ => by simp)
    hqq_paf (fun _ hw => hw.2)
  -- Collar `Sc = KP2 ×ˢ [-2η - εc, 2η + εc]` (`εc = ε1 / 16`) for `Fcas` and `Pi` (needed up to `j = nr`)
  set εc : ℝ := ε1 / 16
  have hεc : 0 < εc := by dsimp only [εc]; linarith
  have hεc_le : εc ≤ D.ε / 2 := by dsimp only [εc]; linarith
  set Sc : Set ((Par × ℝ) × ℝ) := KP2 ×ˢ Icc (-2 * η - εc) (2 * η + εc)
  have hS_sub_Sc : S ⊆ Sc := prod_mono Subset.rfl (Icc_subset_Icc (by linarith) (by linarith))
  have hμ_paf_c : PAF Sc 3 μhM :=
    PAF.of_three (fun w => D.mu0 w.1.1 w.1.2) (fun _ => 0) (fun w => mu2 w.1.1 w.1.2)
      (C := Cmu2' + Cmu2 + 1)
      (fun w hw => ⟨by have := hmu0_bd2 w.1.1 hw.1.1 w.1.2 (abs_le.mpr hw.1.2); linarith [hCmu2],
        by rw [abs_zero]; positivity,
        by have := hmu2_bd w.1.1 hw.1.1 w.1.2 ((abs_le.mpr hw.1.2).trans hδ2_le1); linarith [show 0 ≤ Cmu2' by positivity]⟩)
      0 1 one_pos (fun _ _ _ _ => by dsimp only [μhM]; simp)
  have hh2_paf_c : PAF Sc 3 (fun _ h => h ^ 2) :=
    PAF.of_three (fun _ => 0) (fun _ => 0) (fun _ => 1) (C := 1) (fun _ _ => by norm_num) 0 1 one_pos
      (fun _ _ _ _ => by simp)
  have hpp_sh_c : ∀ c : ℝ, PAF Sc 3 (fun w h => ppM w (w.2 + c * h) h) := fun c => by
    have h0 := PAF.shift (S := Sc) (by dsimp only [εc]; linarith : -2 * η - ε1 / 2 < -2 * η - εc)
      (by dsimp only [εc]; linarith : 2 * η + εc < 2 * η + ε1 / 2) hB0 (fun w => pcP0 F uc w.1.1) Prod.snd
      (fun w hw => (hBSB w.1.1 hw.1.1 w.1.2 hw.1.2).2.2.1) (fun _ hw => hw.2) c
    have h2 := PAF.shift (S := Sc) (by dsimp only [εc]; linarith : -2 * η - ε1 / 2 < -2 * η - εc)
      (by dsimp only [εc]; linarith : 2 * η + εc < 2 * η + ε1 / 2) hB0 (fun w => pcP2 F uc w.1.1) Prod.snd
      (fun w hw => (hBSB w.1.1 hw.1.1 w.1.2 hw.1.2).2.2.2.1) (fun _ hw => hw.2) c
    exact (h0.add (hh2_paf_c.mul h2)).congr fun _ _ _ => rfl
  obtain ⟨-, hcas_paf, Bp, δp, hδp, hPi_bd⟩ := pc_model_family_facts
    (S := Sc) (L := -2 * η - ε1 / 2) (R := 2 * η + ε1 / 2) (a' := -2 * η - εc) (b' := 2 * η + εc) (B := B)
    (by dsimp only [εc]; linarith) (by dsimp only [εc]; linarith) hB0
    (fun w => D.zeta w.1.1 w.1.2) (fun w => g0PC w.1.1 w.1.2) μhM ppM (fun _ _ _ => 0) Prod.snd
    (fun w hw => (hBSB w.1.1 hw.1.1 w.1.2 hw.1.2).1)
    (fun w hw => (hBSB w.1.1 hw.1.1 w.1.2 hw.1.2).2.1)
    hμ_paf_c
    ((hpp_sh_c (1 / 2)).congr fun _ _ _ => by ring_nf)
    ((hpp_sh_c (-1 / 2)).congr fun _ _ _ => by ring_nf)
    ((hpp_sh_c 0).congr fun _ _ _ => by simp)
    (PAF.const 3 0) (fun _ hw => hw.2)
  -- Pointwise `K = 0` engine on `Sc` for Casoratian `O(h^2)` and `defect1` `O(h^3)`
  have hK0_pt : ∀ w ∈ Sc,
      (∃ C δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
        |defectRow (ppM w) (qqM w) (fun u _ => g0PC w.1.1 w.1.2 u) (fun _ _ => 0)
          (pcPiP (D.zeta w.1.1 w.1.2) (μhM w)) (pcPiM (D.zeta w.1.1 w.1.2) (μhM w)) w.2 h 1| ≤ C * |h| ^ 2) ∧
      (∃ C δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
        |Fcas (ppM w) (fun u _ => g0PC w.1.1 w.1.2 u) (fun _ _ => 0)
          (pcPiM (D.zeta w.1.1 w.1.2) (μhM w)) w.2 h - (-1)| ≤ C * |h| ^ 2) := by
    intro w hw
    have hεk : 0 < ε1 / 8 := by linarith
    have hsub_k : ∀ u ∈ Icc (w.2 - 2 * (ε1 / 8)) (w.2 + 2 * (ε1 / 8)), u ∈ Ioo (-2 * η - ε1 / 2) (2 * η + ε1 / 2) := fun u hu =>
      ⟨by dsimp only [Sc, εc] at hw; linarith [hu.1, hw.2.1], by dsimp only [Sc, εc] at hw; linarith [hu.2, hw.2.2]⟩
    have hμ_u : PAF (univ : Set Unit) 3 (fun _ h => μhM w h) :=
      PAF.of_three (fun _ => D.mu0 w.1.1 w.1.2) (fun _ => 0) (fun _ => mu2 w.1.1 w.1.2)
        (C := |D.mu0 w.1.1 w.1.2| + |mu2 w.1.1 w.1.2| + 1)
        (fun _ _ => ⟨by linarith [abs_nonneg (mu2 w.1.1 w.1.2)], by rw [abs_zero]; positivity,
          by linarith [abs_nonneg (D.mu0 w.1.1 w.1.2)]⟩)
        0 1 one_pos (fun _ _ _ _ => by dsimp only [μhM]; simp)
    have hI_k : Icc (w.2 - ε1 / 8) (w.2 + ε1 / 8) ⊆ Icc (-2 * η - ε1 / 4) (2 * η + ε1 / 4) :=
      Icc_subset_Icc (by dsimp only [Sc, εc] at hw; linarith [hw.2.1]) (by dsimp only [Sc, εc] at hw; linarith [hw.2.2])
    have hpp_k : ∀ c : ℝ, PAF (Icc (w.2 - ε1 / 8) (w.2 + ε1 / 8)) 3 (fun u h => ppM w (u + c * h) h) := fun c => by
      have h0 := PAF.shift (by linarith : -2 * η - ε1 / 2 < -2 * η - ε1 / 4)
        (by linarith : 2 * η + ε1 / 4 < 2 * η + ε1 / 2) hB0 (fun _ => pcP0 F uc w.1.1) id
        (fun _ _ => (hBSB w.1.1 hw.1.1 w.1.2 hw.1.2).2.2.1) (fun u hu => hI_k hu) c
      have h2 := PAF.shift (by linarith : -2 * η - ε1 / 2 < -2 * η - ε1 / 4)
        (by linarith : 2 * η + ε1 / 4 < 2 * η + ε1 / 2) hB0 (fun _ => pcP2 F uc w.1.1) id
        (fun _ _ => (hBSB w.1.1 hw.1.1 w.1.2 hw.1.2).2.2.2.1) (fun u hu => hI_k hu) c
      have hh2_k : PAF (Icc (w.2 - ε1 / 8) (w.2 + ε1 / 8)) 3 (fun _ h => h ^ 2) :=
        PAF.of_three (fun _ => 0) (fun _ => 0) (fun _ => 1) (C := 1) (fun _ _ => by norm_num) 0 1 one_pos (fun _ _ _ _ => by simp)
      exact (h0.add (hh2_k.mul h2)).congr fun _ _ _ => rfl
    have hqq_k : PAF (Icc (w.2 - ε1 / 8) (w.2 + ε1 / 8)) 3 (fun u h => qqM w u h) := by
      have hq0_c : ContinuousOn (fun u => pcLanger0 (pcP0 F uc w.1.1) (D.zeta w.1.1 w.1.2) (D.mu0 w.1.1 w.1.2) u)
          (Icc (w.2 - ε1 / 8) (w.2 + ε1 / 8)) := by
        intro u hu
        have huo := hsub_k u ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hζ4 : ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (D.zeta w.1.1 w.1.2) u :=
          ((hζ_jet2'.1 w.1 hw.1).of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 6)).contDiffAt
            (Icc_mem_nhds (by dsimp only [η']; linarith [huo.1]) (by dsimp only [η']; linarith [huo.2]))
        have hP0_c : ContinuousAt (pcP0 F uc w.1.1) u :=
          ((hP0_Je.1 w.1 hw.1).contDiffAt (hI2m_nhds u ⟨huo.1.le, huo.2.le⟩)).continuousAt
        have hζ_c : ContinuousAt (D.zeta w.1.1 w.1.2) u := hζ4.continuousAt
        have hζ'_c : ContinuousAt (deriv (D.zeta w.1.1 w.1.2)) u :=
          (hζ4.derivWithin (m := ((1 : ℕ) : WithTop ℕ∞)) (by norm_num)).continuousAt
        unfold pcLanger0 weberFlowA
        have : ContinuousAt (fun v => 2 * pcP0 F uc w.1.1 v *
            weberF1 ((D.zeta w.1.1 w.1.2 v ^ 2 / 4 - D.mu0 w.1.1 w.1.2) * deriv (D.zeta w.1.1 w.1.2) v ^ 2)) u :=
          (continuousAt_const.mul hP0_c).mul (weberF1_continuous.continuousAt.comp
            ((((hζ_c.pow 2).div_const 4).sub continuousAt_const).mul (hζ'_c.pow 2)))
        exact this.continuousWithinAt
      obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn hq0_c
      have hq0_p : PAF (Icc (w.2 - ε1 / 8) (w.2 + ε1 / 8)) 3
          (fun u _ => pcLanger0 (pcP0 F uc w.1.1) (D.zeta w.1.1 w.1.2) (D.mu0 w.1.1 w.1.2) u) :=
        PAF.of_three (fun u => pcLanger0 (pcP0 F uc w.1.1) (D.zeta w.1.1 w.1.2) (D.mu0 w.1.1 w.1.2) u)
          (fun _ => 0) (fun _ => 0) (C := max Mq 0)
          (fun u hu => ⟨le_trans (by simpa [Real.norm_eq_abs] using hMq u hu) (le_max_left _ _),
            by simp [le_max_right Mq 0], by simp [le_max_right Mq 0]⟩)
          0 1 one_pos (fun _ _ _ _ => by simp)
      have hq2_p : PAF (Icc (w.2 - ε1 / 8) (w.2 + ε1 / 8)) 3 (fun u _ => pcQ2 F uc w.1.1 u) :=
        (PAF.shift (S := Icc (w.2 - ε1 / 8) (w.2 + ε1 / 8))
          (L := -2 * η - ε1 / 2) (R := 2 * η + ε1 / 2) (a' := -2 * η - ε1 / 4) (b' := 2 * η + ε1 / 4)
          (by linarith) (by linarith) hB0 (fun _ => pcQ2 F uc w.1.1) id
          (fun _ _ => (hBSB w.1.1 hw.1.1 w.1.2 hw.1.2).2.2.2.2) (fun u hu => hI_k hu) 0).congr fun _ _ _ => by simp
      have hh2_k : PAF (Icc (w.2 - ε1 / 8) (w.2 + ε1 / 8)) 3 (fun _ h => h ^ 2) :=
        PAF.of_three (fun _ => 0) (fun _ => 0) (fun _ => 1) (C := 1) (fun _ _ => by norm_num) 0 1 one_pos (fun _ _ _ _ => by simp)
      exact (hq0_p.add (hh2_k.mul hq2_p)).congr fun _ _ _ => rfl
    have hK0 := pc_K0_engine (a := w.2) (b := w.2) (η := ε1 / 8) (ζ := D.zeta w.1.1 w.1.2)
      (μh := μhM w) (pp := ppM w) (qq := qqM w) le_rfl hεk
      (fun t => by dsimp only [μhM]; ring) hμ_u
      (fun s t => by dsimp only [ppM]; ring) (fun u t => by dsimp only [qqM]; ring)
      (fun u hu => ((hζ_jet2'.1 w.1 hw.1).of_le (by norm_num : ((4 : ℕ) : WithTop ℕ∞) ≤ 6)).contDiffAt
        (Icc_mem_nhds (by dsimp only [η']; linarith [(hsub_k u hu).1]) (by dsimp only [η']; linarith [(hsub_k u hu).2])))
      (fun u hu => ((hP0_Je.1 w.1 hw.1).contDiffAt (hI2m_nhds u ⟨(hsub_k u hu).1.le, (hsub_k u hu).2.le⟩)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by dsimp only [ppM]; ring))
      (fun u hu => by
        have hVp := hV0_pos w.1.1 hw.1.1 w.1.2 hw.1.2 u (hI2m_sub_I2e ⟨(hsub_k u hu).1.le, (hsub_k u hu).2.le⟩)
        have e1 : (fun s => ppM w s 0) = pcP0 F uc w.1.1 := funext fun s => by dsimp only [ppM]; ring
        have e2 : μhM w 0 = D.mu0 w.1.1 w.1.2 := by dsimp only [μhM]; ring
        rwa [e1, e2])
      (fun u _ => by
        have e1 : (fun s => ppM w s 0) = pcP0 F uc w.1.1 := funext fun s => by dsimp only [ppM]; ring
        have e2 : μhM w 0 = D.mu0 w.1.1 w.1.2 := by dsimp only [μhM]; ring
        rw [e1, e2]; dsimp only [qqM]; ring)
      hpp_k hqq_k
    refine ⟨?_, ?_⟩
    · obtain ⟨C, δ, hδ, H⟩ := hK0.1 1
      refine ⟨C, δ, hδ, fun h hh => ?_⟩
      simpa [ppM, μhM, g0PC] using H w.2 ⟨le_rfl, le_rfl⟩ h hh
    · obtain ⟨C, δ, hδ, H⟩ := hK0.2
      refine ⟨C, δ, hδ, fun h hh => ?_⟩
      simpa [ppM, μhM, g0PC] using H w.2 ⟨by linarith, by linarith⟩ h hh
  have hcas_m_paf : PAF Sc 3 (fun w h => Fcas (ppM w) (fun u _ => g0PC w.1.1 w.1.2 u) (fun _ _ => 0)
      (pcPiM (D.zeta w.1.1 w.1.2) (μhM w)) w.2 h - (-1)) :=
    hcas_paf.sub (PAF.of_three (fun _ => -1) (fun _ => 0) (fun _ => 0) (C := 1) (fun _ _ => by norm_num) 0 1 one_pos
      (fun _ _ _ _ => by simp))
  obtain ⟨Ccas_m, δcas, hδcas, hcas_m_bd⟩ := uniform_of_paf_pointwise hcas_m_paf (fun w hw => (hK0_pt w hw).2)
  have hdef1_odd : ∀ w ∈ S, ∀ h : ℝ,
      defectRow (ppM w) (qqM w) (fun u _ => g0PC w.1.1 w.1.2 u) (fun _ _ => 0)
        (pcPiP (D.zeta w.1.1 w.1.2) (μhM w)) (pcPiM (D.zeta w.1.1 w.1.2) (μhM w)) w.2 (-h) 1 =
      -(defectRow (ppM w) (qqM w) (fun u _ => g0PC w.1.1 w.1.2 u) (fun _ _ => 0)
        (pcPiP (D.zeta w.1.1 w.1.2) (μhM w)) (pcPiM (D.zeta w.1.1 w.1.2) (μhM w)) w.2 h 1) := by
    intro w _ h
    have hμe : ∀ t, μhM w (-t) = μhM w t := fun t => by dsimp only [μhM]; ring
    have hpar := pc_par_Pi (D.zeta w.1.1 w.1.2) (μhM w) hμe w.2 h
    have hpar' := pc_par_Pi (D.zeta w.1.1 w.1.2) (μhM w) hμe w.2 (-h)
    rw [neg_neg] at hpar'
    have h01P : pcPiP (D.zeta w.1.1 w.1.2) (μhM w) w.2 (-h) 0 1 = -(pcPiM (D.zeta w.1.1 w.1.2) (μhM w) w.2 h 0 1) := by
      have := congrFun (congrFun hpar 0) 1
      simp only [Sg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, mul_neg] at this
      linarith
    have h01M : pcPiM (D.zeta w.1.1 w.1.2) (μhM w) w.2 (-h) 0 1 = -(pcPiP (D.zeta w.1.1 w.1.2) (μhM w) w.2 h 0 1) := by
      have := congrFun (congrFun hpar' 0) 1
      simp only [Sg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, mul_neg] at this
      linarith
    simp only [defectRow, vrow, rowMul, Matrix.cons_val_zero, Matrix.cons_val_one, h01P, h01M]
    have hpp1 : ppM w (w.2 + -h / 2) (-h) = ppM w (w.2 - h / 2) h := by
      have e1 : w.2 + -h / 2 = w.2 - h / 2 := by ring
      rw [e1]; dsimp only [ppM]; ring
    have hpp2 : ppM w (w.2 - -h / 2) (-h) = ppM w (w.2 + h / 2) h := by
      have e1 : w.2 - -h / 2 = w.2 + h / 2 := by ring
      rw [e1]; dsimp only [ppM]; ring
    have e3 : w.2 + -h = w.2 - h := by ring
    have e4 : w.2 - -h = w.2 + h := by ring
    rw [hpp1, hpp2, e3, e4]; ring
  obtain ⟨Cdef1_m, δdef1, hδdef1, hdef1_m_bd⟩ := paf3_odd_of_sq_bound (hdef_paf 1) hdef1_odd (fun w hw => (hK0_pt w (hS_sub_Sc hw)).1)
  -- `A2tot` continuity, bound, and `O(|h|^3)` remainder for `defect0`
  let A2tot : ((Par × ℝ) × ℝ) → ℝ := fun w =>
    pcDefectA2ZeroAt (pcP0 F uc w.1.1) (pcP2 F uc w.1.1) (pcQ2 F uc w.1.1) (D.zeta w.1.1 w.1.2) (D.mu0 w.1.1 w.1.2) w.2 -
      mu2 w.1.1 w.1.2 * (deriv (D.zeta w.1.1 w.1.2) w.2 *
        Real.sqrt (pcV0bar (pcP0 F uc w.1.1) (D.zeta w.1.1 w.1.2) (D.mu0 w.1.1 w.1.2) w.2))
  have hA2_bd_ex : ∃ MA2 : ℝ, 0 ≤ MA2 ∧ ∀ w ∈ S, |A2tot w| ≤ MA2 := by
    have hcont : ContinuousOn A2tot S := by
      have hζ0_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => D.zeta w.1.1 w.1.2 w.2) S :=
        (hζ_jet2'.cont).mono (prod_mono Subset.rfl (Icc_subset_Icc (by dsimp only [η']; linarith) (by dsimp only [η']; linarith)))
      have hζ1_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => deriv (D.zeta w.1.1 w.1.2) w.2) S :=
        (JetFam.iterate_deriv_interior (by linarith) hI2_lt (by dsimp only [η']; linarith) (by dsimp only [η']; linarith) 1 hζ_jet2').cont
      have hζ2_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => deriv^[2] (D.zeta w.1.1 w.1.2) w.2) S :=
        (JetFam.iterate_deriv_interior (by linarith) hI2_lt (by dsimp only [η']; linarith) (by dsimp only [η']; linarith) 2 hζ_jet2').cont
      have hζ3_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => deriv^[3] (D.zeta w.1.1 w.1.2) w.2) S :=
        (JetFam.iterate_deriv_interior (by linarith) hI2_lt (by dsimp only [η']; linarith) (by dsimp only [η']; linarith) 3 hζ_jet2').cont
      have hV0_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => pcV0bar (pcP0 F uc w.1.1) (D.zeta w.1.1 w.1.2) (D.mu0 w.1.1 w.1.2) w.2) S :=
        hV0_J5.cont.mono (prod_mono Subset.rfl hI2_sub_I2e)
      have hG0_0c : ContinuousOn (fun w : (Par × ℝ) × ℝ => g0PC w.1.1 w.1.2 w.2) S :=
        hG0_J5.cont.mono (prod_mono Subset.rfl hI2_sub_I2e)
      have hG0_1c : ContinuousOn (fun w : (Par × ℝ) × ℝ => deriv (g0PC w.1.1 w.1.2) w.2) S :=
        (JetFam.iterate_deriv_interior hI2e_lt hI2_lt (by dsimp only [η']; linarith) (by dsimp only [η']; linarith) 1
          hG0_J5).cont
      have hG0_2c : ContinuousOn (fun w : (Par × ℝ) × ℝ => deriv^[2] (g0PC w.1.1 w.1.2) w.2) S :=
        (JetFam.iterate_deriv_interior hI2e_lt hI2_lt (by dsimp only [η']; linarith) (by dsimp only [η']; linarith) 2 hG0_J5).cont
      have hP0_0c : ContinuousOn (fun w : (Par × ℝ) × ℝ => pcP0 F uc w.1.1 w.2) S :=
        hP0_Je.cont.mono (prod_mono Subset.rfl hI2_sub_I2e)
      have hP0_1c : ContinuousOn (fun w : (Par × ℝ) × ℝ => deriv (pcP0 F uc w.1.1) w.2) S :=
        (JetFam.iterate_deriv_interior hI2e_lt hI2_lt (by dsimp only [η']; linarith) (by dsimp only [η']; linarith) 1
          hP0_Je).cont
      have hP0_2c : ContinuousOn (fun w : (Par × ℝ) × ℝ => deriv^[2] (pcP0 F uc w.1.1) w.2) S :=
        (JetFam.iterate_deriv_interior hI2e_lt hI2_lt (by dsimp only [η']; linarith) (by dsimp only [η']; linarith) 2 hP0_Je).cont
      have hP2_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => pcP2 F uc w.1.1 w.2) S :=
        hP2_Je.cont.mono (prod_mono Subset.rfl hI2_sub_I2e)
      have hQ2_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => pcQ2 F uc w.1.1 w.2) S :=
        hQ2_Je.cont.mono (prod_mono Subset.rfl hI2_sub_I2e)
      have hμ0_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => D.mu0 w.1.1 w.1.2) S :=
        (D.mu0_cont.mono hsub20).comp (continuousOn_fst (s := S)) (fun w hw => hw.1)
      have hμ2_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => mu2 w.1.1 w.1.2) S :=
        (hmu2_cont.mono hsub21).comp (continuousOn_fst (s := S)) (fun w hw => hw.1)
      have hq_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => D.zeta w.1.1 w.1.2 w.2 ^ 2 / 4 - D.mu0 w.1.1 w.1.2) S :=
        ((hζ0_c.pow 2).div_const 4).sub hμ0_c
      have hFA_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => weberFlowA (D.zeta w.1.1 w.1.2 w.2 ^ 2 / 4 - D.mu0 w.1.1 w.1.2)
          (deriv (D.zeta w.1.1 w.1.2) w.2)) S := by
        unfold weberFlowA; exact weberF1_continuous.comp_continuousOn (hq_c.mul (hζ1_c.pow 2))
      have hFB_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => weberFlowB (D.zeta w.1.1 w.1.2 w.2 ^ 2 / 4 - D.mu0 w.1.1 w.1.2)
          (deriv (D.zeta w.1.1 w.1.2) w.2)) S := by
        unfold weberFlowB; exact hζ1_c.mul (weberF2_continuous.comp_continuousOn (hq_c.mul (hζ1_c.pow 2)))
      have hm3 : ContinuousOn (fun w : (Par × ℝ) × ℝ =>
          ![D.zeta w.1.1 w.1.2 w.2 ^ 2 / 4 - D.mu0 w.1.1 w.1.2, D.zeta w.1.1 w.1.2 w.2, deriv (D.zeta w.1.1 w.1.2) w.2]) S :=
        continuousOn_pi.mpr fun i => by fin_cases i; exacts [hq_c, hζ0_c, hζ1_c]
      have hU1_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => pcFlowU1 (D.zeta w.1.1 w.1.2 w.2 ^ 2 / 4 - D.mu0 w.1.1 w.1.2)
          (D.zeta w.1.1 w.1.2 w.2) (deriv (D.zeta w.1.1 w.1.2) w.2)) S :=
        ((pcFlowU1_contDiff (n := 0)).continuous.comp_continuousOn hm3).congr fun _ _ => rfl
      have hU1'_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => pcFlowU1' (D.zeta w.1.1 w.1.2 w.2 ^ 2 / 4 - D.mu0 w.1.1 w.1.2)
          (D.zeta w.1.1 w.1.2 w.2) (deriv (D.zeta w.1.1 w.1.2) w.2)) S :=
        ((pcFlowU1'_contDiff (n := 0)).continuous.comp_continuousOn hm3).congr fun _ _ => rfl
      have hU2_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => pcFlowU2Zero (D.zeta w.1.1 w.1.2 w.2 ^ 2 / 4 - D.mu0 w.1.1 w.1.2)
          (D.zeta w.1.1 w.1.2 w.2) (deriv (D.zeta w.1.1 w.1.2) w.2)) S :=
        ((pcFlowU2Zero_contDiff (n := 0)).continuous.comp_continuousOn hm3).congr fun _ _ => rfl
      have hC1_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => pcPiPCoeff1 (D.zeta w.1.1 w.1.2 w.2 ^ 2 / 4 - D.mu0 w.1.1 w.1.2)
          (D.zeta w.1.1 w.1.2 w.2) (deriv (D.zeta w.1.1 w.1.2) w.2) (deriv^[2] (D.zeta w.1.1 w.1.2) w.2)) S := by
        unfold pcPiPCoeff1; exact ((continuousOn_const.mul hζ2_c).mul (hq_c.mul hFB_c)).add hU1_c
      have hC2_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => pcPiPCoeff2Zero (D.zeta w.1.1 w.1.2 w.2 ^ 2 / 4 - D.mu0 w.1.1 w.1.2)
          (D.zeta w.1.1 w.1.2 w.2) (deriv (D.zeta w.1.1 w.1.2) w.2) (deriv^[2] (D.zeta w.1.1 w.1.2) w.2)
          (deriv^[3] (D.zeta w.1.1 w.1.2) w.2)) S := by
        unfold pcPiPCoeff2Zero
        exact ((((continuousOn_const.mul hζ3_c).mul (hq_c.mul hFB_c)).add
          (((continuousOn_const.mul (hζ2_c.pow 2)).mul (hq_c.mul hFA_c)))).add
          ((continuousOn_const.mul hζ2_c).mul hU1'_c)).add hU2_c
      dsimp only [A2tot]; unfold pcDefectA2ZeroAt pcDefectA2Zero
      have hpart1 : ContinuousOn (fun w : (Par × ℝ) × ℝ =>
          2 * (pcP0 F uc w.1.1 w.2 * g0PC w.1.1 w.1.2 w.2 *
                pcPiPCoeff2Zero (D.zeta w.1.1 w.1.2 w.2 ^ 2 / 4 - D.mu0 w.1.1 w.1.2)
                  (D.zeta w.1.1 w.1.2 w.2) (deriv (D.zeta w.1.1 w.1.2) w.2)
                  (deriv^[2] (D.zeta w.1.1 w.1.2) w.2) (deriv^[3] (D.zeta w.1.1 w.1.2) w.2) +
              (1 / 2 * deriv (pcP0 F uc w.1.1) w.2 * g0PC w.1.1 w.1.2 w.2 +
                pcP0 F uc w.1.1 w.2 * deriv (g0PC w.1.1 w.1.2) w.2) *
                pcPiPCoeff1 (D.zeta w.1.1 w.1.2 w.2 ^ 2 / 4 - D.mu0 w.1.1 w.1.2)
                  (D.zeta w.1.1 w.1.2 w.2) (deriv (D.zeta w.1.1 w.1.2) w.2)
                  (deriv^[2] (D.zeta w.1.1 w.1.2) w.2) +
              (1 / 8 * deriv^[2] (pcP0 F uc w.1.1) w.2 * g0PC w.1.1 w.1.2 w.2 +
                pcP2 F uc w.1.1 w.2 * g0PC w.1.1 w.1.2 w.2 +
                1 / 2 * deriv (pcP0 F uc w.1.1) w.2 * deriv (g0PC w.1.1 w.1.2) w.2 +
                1 / 2 * pcP0 F uc w.1.1 w.2 * deriv^[2] (g0PC w.1.1 w.1.2) w.2) *
                weberFlowA (D.zeta w.1.1 w.1.2 w.2 ^ 2 / 4 - D.mu0 w.1.1 w.1.2) (deriv (D.zeta w.1.1 w.1.2) w.2)) -
          pcQ2 F uc w.1.1 w.2 * g0PC w.1.1 w.1.2 w.2) S :=
        (continuousOn_const.mul ((((hP0_0c.mul hG0_0c).mul hC2_c).add
          ((((continuousOn_const.mul hP0_1c).mul hG0_0c).add (hP0_0c.mul hG0_1c)).mul hC1_c)).add
          ((((((continuousOn_const.mul hP0_2c).mul hG0_0c).add (hP2_c.mul hG0_0c)).add
            ((continuousOn_const.mul hP0_1c).mul hG0_1c)).add
            ((continuousOn_const.mul hP0_0c).mul hG0_2c)).mul hFA_c))).sub (hQ2_c.mul hG0_0c)
      exact (hpart1.sub (hμ2_c.mul (hζ1_c.mul hV0_c.sqrt))).congr fun w _ => by
        simp only [Pi.sub_apply, Pi.mul_apply, g0PC]; ring
    obtain ⟨MA2, hMA2⟩ := hS_comp.exists_bound_of_continuousOn hcont
    exact ⟨max MA2 0, le_max_right _ _, fun w hw => le_trans (by simpa [Real.norm_eq_abs] using hMA2 w hw) (le_max_left _ _)⟩
  obtain ⟨MA2, hMA20, hA2_bd⟩ := hA2_bd_ex
  have hA2_paf : PAF S 3 (fun w h => h ^ 2 * A2tot w) :=
    PAF.of_three (fun _ => 0) (fun _ => 0) A2tot (C := MA2)
      (fun w hw => ⟨by simpa using hMA20, by simpa using hMA20, hA2_bd w hw⟩) 0 1 one_pos (fun _ _ _ _ => by simp)
  obtain ⟨Cdef0_rem, δdef0, hδdef0, hdef0_rem_bd⟩ := uniform_of_paf3_cube_pointwise ((hdef_paf 0).sub hA2_paf) (by
    intro w hw
    have hζ4 : ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (D.zeta w.1.1 w.1.2) w.2 :=
      ((hζ_jet2'.1 w.1 hw.1).of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 6)).contDiffAt
        (Icc_mem_nhds (by dsimp only [η']; linarith [hw.2.1]) (by dsimp only [η']; linarith [hw.2.2]))
    have hP0_3 : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (pcP0 F uc w.1.1) w.2 :=
      (hP0_Je.1 w.1 hw.1).contDiffAt (hI2m_nhds w.2 (hI2_sub_I2m hw.2))
    have hP2_3 : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (pcP2 F uc w.1.1) w.2 :=
      (hP2_Je.1 w.1 hw.1).contDiffAt (hI2m_nhds w.2 (hI2_sub_I2m hw.2))
    have hVp := hV0_pos w.1.1 hw.1.1 w.1.2 hw.1.2 w.2 (hI2_sub_I2e hw.2)
    obtain ⟨C, δ, hδ, H⟩ := pcDefect0_h2_coeff (Q2 := pcQ2 F uc w.1.1) (μ0 := D.mu0 w.1.1 w.1.2)
      (μ2 := mu2 w.1.1 w.1.2) hζ4 hP0_3 hP2_3 hVp
    refine ⟨C, δ, hδ, fun h hh => ?_⟩
    have h1 := H h hh
    dsimp only [ppM, qqM, μhM, g0PC, A2tot, pcDefectA2ZeroAt]
    convert h1 using 2; ring)
  -- Uniform bound `|A2tot w| ≤ C_A2_rho * (|ζ^2 - 4 μ0| + |ζ|)`
  obtain ⟨MV0, hMV0⟩ := (hKP2_comp.prod isCompact_Icc).exists_bound_of_continuousOn hV0_J5.cont
  set Bv : ℝ := Real.sqrt (max MV0 0)
  set C_A2_in : ℝ := (1 / 2) * (D.dp * Bv) * CB1
  set C_A2_rho : ℝ := max C_A2_in (MA2 / Rz)
  have hC_A2_nn : 0 ≤ C_A2_rho := le_trans (by positivity : (0 : ℝ) ≤ MA2 / Rz) (le_max_right _ _)
  have hA2_rho : ∀ w ∈ S, |A2tot w| ≤ C_A2_rho * (|D.zeta w.1.1 w.1.2 w.2 ^ 2 - 4 * D.mu0 w.1.1 w.1.2| + |D.zeta w.1.1 w.1.2 w.2|) := by
    intro w hw
    by_cases hzx : |D.zeta w.1.1 w.1.2 w.2| ≤ Rz
    · have hx_in : w.2 ∈ Icc (-η) η := by
        have hα_bd : |w.1.2| ≤ D.δ0 := (abs_le.mpr hw.1.2).trans hδ2_le0
        have hcd := (D.zeta_jet.1 w.1 (hsub20 hw.1)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 6)
        have hsm : ∀ a b : ℝ, a ∈ I2 → b ∈ I2 → a < b → D.dm * (b - a) ≤ D.zeta w.1.1 w.1.2 b - D.zeta w.1.1 w.1.2 a := by
          intro a b ha hb hab
          obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (D.zeta w.1.1 w.1.2) hab
            (hcd.continuousOn.mono (Icc_subset_Icc (by linarith [ha.1, D.hε]) (by linarith [hb.2, D.hε])))
            (fun y hy => ((hcd.contDiffAt (Icc_mem_nhds (by linarith [ha.1, hy.1, D.hε])
              (by linarith [hb.2, hy.2, D.hε]))).differentiableAt (by simp)).differentiableWithinAt)
          have hd := (D.zeta_deriv w.1.1 hw.1.1 w.1.2 hα_bd ξ (abs_le.mpr ⟨by linarith [ha.1, hξ.1], by linarith [hb.2, hξ.2]⟩)).1
          have heq' : D.zeta w.1.1 w.1.2 b - D.zeta w.1.1 w.1.2 a = deriv (D.zeta w.1.1 w.1.2) ξ * (b - a) :=
            ((eq_div_iff (sub_pos.mpr hab).ne').mp hEq).symm
          nlinarith only [hd, heq', hab]
        have h0_bd : |D.zeta w.1.1 w.1.2 0| ≤ Rz / 2 :=
          (D.zeta_alpha w.1.1 hw.1.1 w.1.2 hα_bd).trans
            ((mul_le_mul_of_nonneg_left (abs_le.mpr hw.1.2) D.hcZ.le).trans hδ2_cZ)
        have h0I : (0 : ℝ) ∈ I2 := ⟨by linarith, by linarith⟩
        have hdm_eta : 0 < D.dm * η := mul_pos D.hdm hη
        constructor
        · by_contra! hlt
          have h1 := hsm w.2 0 hw.2 h0I (by linarith)
          have h2 := (abs_le.mp hzx).1; have h3 := (abs_le.mp h0_bd).2
          rw [hRz_eq] at h2 h3
          have h4 : D.dm * η < D.dm * (0 - w.2) := mul_lt_mul_of_pos_left (by linarith) D.hdm
          linarith only [h1, h2, h3, h4, hdm_eta]
        · by_contra! hgt
          have h1 := hsm 0 w.2 h0I hw.2 (by linarith)
          have h2 := (abs_le.mp hzx).2; have h3 := (abs_le.mp h0_bd).1
          rw [hRz_eq] at h2 h3
          have h4 : D.dm * η < D.dm * (w.2 - 0) := mul_lt_mul_of_pos_left (by linarith) D.hdm
          linarith only [h1, h2, h3, h4, hdm_eta]
      have hc := hcancel w.1.1 hw.1.1 w.1.2 (Icc_subset_Icc (by linarith) hδ2_le1 hw.1.2) w.2 hx_in hzx
      change |A2tot w| ≤ _
      dsimp only [A2tot]
      rw [hc, abs_mul, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), neg_neg]
      have hd_le : |deriv (D.zeta w.1.1 w.1.2) w.2| ≤ D.dp := by
        have hd := D.zeta_deriv w.1.1 hw.1.1 w.1.2 ((abs_le.mpr hw.1.2).trans hδ2_le0) w.2
          (abs_le.mpr ⟨by linarith [hw.2.1], hw.2.2⟩)
        rw [abs_of_pos (lt_of_lt_of_le D.hdm hd.1)]; exact hd.2
      have hv_le : |Real.sqrt (pcV0bar (pcP0 F uc w.1.1) (D.zeta w.1.1 w.1.2) (D.mu0 w.1.1 w.1.2) w.2)| ≤ Bv := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        have h1 := hMV0 (w.1, w.2) ⟨hw.1, hI2_sub_I2e hw.2⟩
        rw [Real.norm_of_nonneg (hV0_pos w.1.1 hw.1.1 w.1.2 hw.1.2 w.2 (hI2_sub_I2e hw.2)).le] at h1
        exact Real.sqrt_le_sqrt (h1.trans (le_max_left _ _))
      have hB1_0 := hB1_bd w.1.1 hw.1.1 w.1.2 (Icc_subset_Icc (by linarith) hδ2_le1 hw.1.2) 0 (by omega)
        (D.zeta w.1.1 w.1.2 w.2) (abs_le.mp hzx)
      rw [iteratedDerivWithin_zero] at hB1_0
      have hB1_1 := hB1_bd w.1.1 hw.1.1 w.1.2 (Icc_subset_Icc (by linarith) hδ2_le1 hw.1.2) 1 (by omega)
        (D.zeta w.1.1 w.1.2 w.2) (abs_le.mp hzx)
      rw [iteratedDerivWithin_one] at hB1_1
      have hode_bd : |(D.zeta w.1.1 w.1.2 w.2 ^ 2 - 4 * D.mu0 w.1.1 w.1.2) *
            derivWithin (B1hat w.1.1 w.1.2) (Icc (-Rz) Rz) (D.zeta w.1.1 w.1.2 w.2) +
            D.zeta w.1.1 w.1.2 w.2 * B1hat w.1.1 w.1.2 (D.zeta w.1.1 w.1.2 w.2)| ≤
          CB1 * (|D.zeta w.1.1 w.1.2 w.2 ^ 2 - 4 * D.mu0 w.1.1 w.1.2| + |D.zeta w.1.1 w.1.2 w.2|) := by
        calc _ ≤ |(D.zeta w.1.1 w.1.2 w.2 ^ 2 - 4 * D.mu0 w.1.1 w.1.2) *
              derivWithin (B1hat w.1.1 w.1.2) (Icc (-Rz) Rz) (D.zeta w.1.1 w.1.2 w.2)| +
              |D.zeta w.1.1 w.1.2 w.2 * B1hat w.1.1 w.1.2 (D.zeta w.1.1 w.1.2 w.2)| := abs_add_le _ _
          _ = |D.zeta w.1.1 w.1.2 w.2 ^ 2 - 4 * D.mu0 w.1.1 w.1.2| *
              |derivWithin (B1hat w.1.1 w.1.2) (Icc (-Rz) Rz) (D.zeta w.1.1 w.1.2 w.2)| +
              |D.zeta w.1.1 w.1.2 w.2| * |B1hat w.1.1 w.1.2 (D.zeta w.1.1 w.1.2 w.2)| := by rw [abs_mul, abs_mul]
          _ ≤ |D.zeta w.1.1 w.1.2 w.2 ^ 2 - 4 * D.mu0 w.1.1 w.1.2| * CB1 + |D.zeta w.1.1 w.1.2 w.2| * CB1 :=
              add_le_add (mul_le_mul_of_nonneg_left hB1_1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hB1_0 (abs_nonneg _))
          _ = _ := by ring
      have hdv : |deriv (D.zeta w.1.1 w.1.2) w.2 * Real.sqrt (pcV0bar (pcP0 F uc w.1.1) (D.zeta w.1.1 w.1.2) (D.mu0 w.1.1 w.1.2) w.2)| ≤
          D.dp * Bv := by rw [abs_mul]; exact mul_le_mul hd_le hv_le (abs_nonneg _) hdp.le
      calc _ ≤ (1 / 2) * (D.dp * Bv) *
            (CB1 * (|D.zeta w.1.1 w.1.2 w.2 ^ 2 - 4 * D.mu0 w.1.1 w.1.2| + |D.zeta w.1.1 w.1.2 w.2|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdv (by norm_num)) hode_bd (abs_nonneg _) (by positivity)
        _ = C_A2_in * (|D.zeta w.1.1 w.1.2 w.2 ^ 2 - 4 * D.mu0 w.1.1 w.1.2| + |D.zeta w.1.1 w.1.2 w.2|) := by
            dsimp only [C_A2_in]; ring
        _ ≤ C_A2_rho * _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at hzx
      calc |A2tot w| ≤ MA2 := hA2_bd w hw
        _ = (MA2 / Rz) * Rz := by field_simp [hRz.ne']
        _ ≤ (MA2 / Rz) * |D.zeta w.1.1 w.1.2 w.2| := mul_le_mul_of_nonneg_left hzx.le (by positivity)
        _ ≤ C_A2_rho * (|D.zeta w.1.1 w.1.2 w.2 ^ 2 - 4 * D.mu0 w.1.1 w.1.2| + |D.zeta w.1.1 w.1.2 w.2|) := by
            have h1 : MA2 / Rz ≤ C_A2_rho := le_max_right _ _
            nlinarith only [h1, abs_nonneg (D.zeta w.1.1 w.1.2 w.2 ^ 2 - 4 * D.mu0 w.1.1 w.1.2),
              abs_nonneg (D.zeta w.1.1 w.1.2 w.2), show 0 ≤ MA2 / Rz by positivity]
  refine ⟨δ2, εc, Cmu2, Bg0, gm, Lg, Bp, δp, Ccas_m, δcas, Cdef1_m, δdef1, Cdef0_rem, δdef0, C_A2_rho, mu2,
    hδ2, hδ2_le0, hδ2_μ, hεc, hεc_le, hCmu2, le_max_right _ _, hgm_pos, le_max_right _ _, hδp, hδcas, hδdef1, hδdef0, hC_A2_nn,
    fun μ hμ α hα => hmu2_bd μ hμ α (hα.trans hδ2_le1), hmu2_cont.mono hsub21,
    fun μ hμ α hα x hx => hg0_bd μ hμ α hα x ⟨by dsimp only [η', εc] at hx ⊢; linarith [hx.1], by dsimp only [η', εc] at hx ⊢; linarith [hx.2]⟩,
    hg0_lip,
    fun μ hμ x hx => (hG0_J5.cont.comp ((continuousOn_const.prodMk continuousOn_id).prodMk continuousOn_const)
      (fun α hα => ⟨⟨hμ, abs_le.mp hα⟩, hI2_sub_I2e ⟨by linarith [(abs_le.mp hx).1], (abs_le.mp hx).2⟩⟩)).congr (fun _ _ => rfl),
    fun μ hμ α hα x hx h hh => hPi_bd ((μ, α), x) ⟨⟨hμ, hα⟩, hx⟩ h hh,
    fun μ hμ α hα x hx h hh => hcas_m_bd ((μ, α), x) ⟨⟨hμ, hα⟩, hx⟩ h hh,
    fun μ hμ α hα x hx h hh => hdef1_m_bd ((μ, α), x) ⟨⟨hμ, hα⟩, hx⟩ h hh,
    fun μ hμ α hα x hx h hh => ?_⟩
  have hrem0 := hdef0_rem_bd ((μ, α), x) ⟨⟨hμ, hα⟩, hx⟩ h hh
  have hA2 := hA2_rho ((μ, α), x) ⟨⟨hμ, hα⟩, hx⟩
  set d0 := defectRow (fun x h => pcP0 F uc μ x + h ^ 2 * pcP2 F uc μ x)
    (fun x h => pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x + h ^ 2 * pcQ2 F uc μ x)
    (fun u _ => g0PC μ α u) (fun _ _ => 0)
    (pcPiP (D.zeta μ α) (fun h => D.mu0 μ α + h ^ 2 * mu2 μ α))
    (pcPiM (D.zeta μ α) (fun h => D.mu0 μ α + h ^ 2 * mu2 μ α)) x h 0
  have htri : |d0| ≤ h ^ 2 * |A2tot ((μ, α), x)| + |d0 - h ^ 2 * A2tot ((μ, α), x)| := by
    have e : d0 = h ^ 2 * A2tot ((μ, α), x) + (d0 - h ^ 2 * A2tot ((μ, α), x)) := by ring
    calc |d0| = |h ^ 2 * A2tot ((μ, α), x) + (d0 - h ^ 2 * A2tot ((μ, α), x))| := by rw [← e]
      _ ≤ |h ^ 2 * A2tot ((μ, α), x)| + |d0 - h ^ 2 * A2tot ((μ, α), x)| := abs_add_le _ _
      _ = h ^ 2 * |A2tot ((μ, α), x)| + |d0 - h ^ 2 * A2tot ((μ, α), x)| := by rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
  have h1 : h ^ 2 * |A2tot ((μ, α), x)| ≤ C_A2_rho * (|D.zeta μ α x ^ 2 - 4 * D.mu0 μ α| + |D.zeta μ α x|) * h ^ 2 := by
    have := mul_le_mul_of_nonneg_left hA2 (sq_nonneg h); linarith only [this]
  linarith only [htri, h1, hrem0]

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.pc_model_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pc_model_uniform

end FormalResearch.JacobiEigenvectors.Charts
