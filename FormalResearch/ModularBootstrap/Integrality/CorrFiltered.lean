module

public import FormalResearch.ModularBootstrap.Integrality.FilteredKernel
public import FormalResearch.ModularBootstrap.Integrality.CorrDef
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The filtered angle-shift map (tool for `int:cheb`)

`CFT/modular_bootstrap/paper/integrality.tex`, proof of Lemma INT-M (`int:cheb`), "Filtered right
inverse": the angle-shift equation
`h_j = b_j - ∑_i ∫_0^{h_i} [K_j(θ_i + s) - K_j(θ_i)] ds`
is solved on the sup-norm cube `‖h‖_∞ ≤ ρ = 1/(16 n)` by the contraction mapping theorem.  Here the
integral is written in closed form (`psiK`), and the map is composed with the clamp to the cube so
that the Banach theorem is used on the whole complete space `Fin n → ℝ`.

* `psiK_lip`: on the cube, `|ψ_j(θ_i, t) - ψ_j(θ_i, t')| ≤ ρ C_{ij} |t - t'|` with the cell constants of
  `FilteredKernel.cellC` (`∑_i C_{ij} ≤ (35/24 + 3π/2) n`), so the Lipschitz constant is `< 1/2`;
* `exists_filtered_shift`: for a start vector with `|b_k| ≤ ρ/2` the equation has a solution in the
  cube.

**Proved.**
-/

@[expose] public section

open Real Finset

namespace FormalResearch.ModularBootstrap.Integrality

/-- The Fourier coefficient `(χ_m/m)(cos(m(θ+t)) - cos(mθ) + m t sin(mθ))` of the angle-shift
correction. -/
noncomputable def cpsi (L : ℕ) (θ t : ℝ) (m : ℕ) : ℝ :=
  chiF L m / m * (cos ((m : ℝ) * (θ + t)) - cos ((m : ℝ) * θ) + (m : ℝ) * t * sin ((m : ℝ) * θ))

/-- `ψ_j(θ, t) = -∫_0^t [K_j(θ + s) - K_j(θ)] ds`, in closed form. -/
noncomputable def psiK (L j : ℕ) (θ t : ℝ) : ℝ :=
  (2 / ((2 * L : ℕ) : ℝ)) * ∑ m ∈ range (2 * L), cpsi L θ t m * sin ((m : ℝ) * midAngle (2 * L) j)

lemma psiK_zero (L j : ℕ) (θ : ℝ) : psiK L j θ 0 = 0 := by
  unfold psiK cpsi
  simp

/-- Orthogonality for midpoint sine expansions with arbitrary coefficients. -/
lemma sum_sin_coeff {L : ℕ} (hL : 1 ≤ L) (c : ℕ → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < 2 * L) :
    ∑ j ∈ range (2 * L), sin ((k : ℝ) * midAngle (2 * L) j) *
      ((2 / ((2 * L : ℕ) : ℝ)) * ∑ m ∈ range (2 * L), c m * sin ((m : ℝ) * midAngle (2 * L) j)) =
      c k := by
  have hn : 0 < 2 * L := by omega
  have hnr : ((2 * L : ℕ) : ℝ) ≠ 0 := by positivity
  simp_rw [mul_sum]
  rw [sum_comm]
  have hterm : ∀ m ∈ range (2 * L), ∑ j ∈ range (2 * L),
      sin ((k : ℝ) * midAngle (2 * L) j) * ((2 / ((2 * L : ℕ) : ℝ)) *
        (c m * sin ((m : ℝ) * midAngle (2 * L) j))) = if m = k then c k else 0 := by
    intro m hm
    have hm' := mem_range.1 hm
    by_cases hm0 : m = 0
    · subst hm0
      have h0k : ¬ (0 = k) := by omega
      simp [h0k]
    · have hs := sum_sin_mul_sin hn hkn hm' hk1 (by omega : 1 ≤ m)
      have e : ∑ j ∈ range (2 * L), sin ((k : ℝ) * midAngle (2 * L) j) *
          ((2 / ((2 * L : ℕ) : ℝ)) * (c m * sin ((m : ℝ) * midAngle (2 * L) j))) =
          (2 / ((2 * L : ℕ) : ℝ)) * c m * ∑ j ∈ range (2 * L),
            sin ((k : ℝ) * midAngle (2 * L) j) * sin ((m : ℝ) * midAngle (2 * L) j) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [e, hs]
      by_cases hmk : k = m
      · subst hmk
        simp only [ite_true]
        field_simp
      · have : ¬ m = k := fun h => hmk h.symm
        simp [hmk, this]
  rw [sum_congr rfl hterm]
  simp [hkn]

lemma sum_sin_psiK {L : ℕ} (hL : 1 ≤ L) {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) (θ t : ℝ) :
    ∑ j ∈ range (2 * L), sin ((k : ℝ) * midAngle (2 * L) j) * psiK L j θ t =
      (cos ((k : ℝ) * (θ + t)) - cos ((k : ℝ) * θ) + (k : ℝ) * t * sin ((k : ℝ) * θ)) / k := by
  have := sum_sin_coeff hL (cpsi L θ t) hk1 (by omega : k < 2 * L)
  unfold psiK
  rw [this]
  unfold cpsi
  rw [chiF_of_le hL hkL]
  ring

lemma hasDerivAt_psiK (L j : ℕ) (θ t : ℝ) :
    HasDerivAt (psiK L j θ) (-(kK L j (θ + t) - kK L j θ)) t := by
  unfold psiK
  have hterm : ∀ m ∈ range (2 * L), HasDerivAt
      (fun s => cpsi L θ s m * sin ((m : ℝ) * midAngle (2 * L) j))
      (chiF L m * (sin ((m : ℝ) * θ) - sin ((m : ℝ) * (θ + t))) *
        sin ((m : ℝ) * midAngle (2 * L) j)) t := by
    intro m _
    by_cases hm : (m : ℝ) = 0
    · have h0 : m = 0 := by exact_mod_cast hm
      subst h0
      have : (fun s => cpsi L θ s 0 * sin (((0 : ℕ) : ℝ) * midAngle (2 * L) j)) = fun _ => 0 := by
        funext s; simp [cpsi]
      rw [this]
      simpa using hasDerivAt_const t (0 : ℝ)
    · have h1 := (hasDerivAt_cos_nat m (θ + t)).comp_const_add θ t
      have h2 : HasDerivAt (fun s : ℝ => (m : ℝ) * s * sin ((m : ℝ) * θ))
          ((m : ℝ) * sin ((m : ℝ) * θ)) t := by
        have := ((hasDerivAt_id t).const_mul (m : ℝ)).mul_const (sin ((m : ℝ) * θ))
        simpa using this
      have h3 := (((h1.sub_const (cos ((m : ℝ) * θ))).add h2).const_mul (chiF L m / m)).mul_const
        (sin ((m : ℝ) * midAngle (2 * L) j))
      refine (h3.congr_deriv ?_)
      field_simp
      ring
  have h := (HasDerivAt.fun_sum hterm).const_mul (2 / ((2 * L : ℕ) : ℝ))
  refine h.congr_deriv ?_
  unfold kK
  have : ∑ m ∈ range (2 * L), chiF L m * (sin ((m : ℝ) * θ) - sin ((m : ℝ) * (θ + t))) *
        sin ((m : ℝ) * midAngle (2 * L) j) =
      -(∑ m ∈ range (2 * L), chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) *
          sin ((m : ℝ) * (θ + t)) -
        ∑ m ∈ range (2 * L), chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) * sin ((m : ℝ) * θ)) := by
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun m _ => by ring
  rw [this]
  ring

/-- The radius `ρ = 1/(16 n)` of the cube, `n = 2L`. -/
noncomputable def rhoF (L : ℕ) : ℝ := 1 / (16 * ((2 * L : ℕ) : ℝ))

lemma rhoF_pos {L : ℕ} (hL : 1 ≤ L) : 0 < rhoF L := by
  unfold rhoF
  have : (0 : ℝ) < ((2 * L : ℕ) : ℝ) := by positivity
  positivity

lemma rhoF_le {L : ℕ} (hL : 1 ≤ L) : rhoF L ≤ π / (2 * ((2 * L : ℕ) : ℝ)) := by
  unfold rhoF
  have hn : (0 : ℝ) < ((2 * L : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pi_pos, Real.pi_gt_d2]

lemma cellC_nonneg {L : ℕ} (hL : 1 ≤ L) (j i : ℕ) : 0 ≤ cellC L j i := by
  have := kKd_le_cellC hL j i (u := 0) (by
    rw [abs_zero]; have : (0 : ℝ) < ((2 * L : ℕ) : ℝ) := by positivity
    positivity)
  exact (abs_nonneg _).trans this

/-- `|K_j(θ_i + t) - K_j(θ_i)| ≤ C_{ij} |t|` on the cube. -/
lemma kK_diff_le {L : ℕ} (hL : 1 ≤ L) (j i : ℕ) {t : ℝ} (ht : |t| ≤ rhoF L) :
    |kK L j (midAngle (2 * L) i + t) - kK L j (midAngle (2 * L) i)| ≤ cellC L j i * |t| := by
  set θ := midAngle (2 * L) i with hθ
  have hd : ∀ u : ℝ, HasDerivAt (fun u => kK L j (θ + u)) (kKd L j (θ + u)) u := fun u =>
    (hasDerivAt_kK L j (θ + u)).comp_const_add θ u
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun u => kK L j (θ + u))
    (s := Set.Icc (-rhoF L) (rhoF L)) (x := 0) (y := t) (C := cellC L j i)
    (fun u _ => (hd u).differentiableAt)
    (fun u hu => by
      rw [(hd u).deriv, Real.norm_eq_abs]
      exact kKd_le_cellC hL j i ((abs_le.2 ⟨hu.1, hu.2⟩).trans (rhoF_le hL)))
    (convex_Icc _ _) (by constructor <;> linarith [rhoF_pos hL])
    (by exact ⟨by linarith [(abs_le.1 ht).1], (abs_le.1 ht).2⟩)
  simpa [Real.norm_eq_abs] using h

/-- The Lipschitz estimate of the angle-shift correction on the cube. -/
lemma psiK_lip {L : ℕ} (hL : 1 ≤ L) (j i : ℕ) {t t' : ℝ} (ht : |t| ≤ rhoF L) (ht' : |t'| ≤ rhoF L) :
    |psiK L j (midAngle (2 * L) i) t - psiK L j (midAngle (2 * L) i) t'| ≤
      rhoF L * cellC L j i * |t - t'| := by
  set θ := midAngle (2 * L) i with hθ
  have hC := cellC_nonneg hL j i
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := psiK L j θ)
    (s := Set.Icc (-rhoF L) (rhoF L)) (x := t') (y := t) (C := rhoF L * cellC L j i)
    (fun u _ => (hasDerivAt_psiK L j θ u).differentiableAt)
    (fun u hu => by
      rw [(hasDerivAt_psiK L j θ u).deriv, Real.norm_eq_abs, abs_neg]
      have hu' : |u| ≤ rhoF L := abs_le.2 ⟨hu.1, hu.2⟩
      calc |kK L j (θ + u) - kK L j θ| ≤ cellC L j i * |u| := kK_diff_le hL j i hu'
        _ ≤ cellC L j i * rhoF L := mul_le_mul_of_nonneg_left hu' hC
        _ = rhoF L * cellC L j i := by ring)
    (convex_Icc _ _) (show t' ∈ Set.Icc (-rhoF L) (rhoF L) from ⟨(abs_le.1 ht').1, (abs_le.1 ht').2⟩)
    (show t ∈ Set.Icc (-rhoF L) (rhoF L) from ⟨(abs_le.1 ht).1, (abs_le.1 ht).2⟩)
  simpa [Real.norm_eq_abs] using h

/-- Clamp to `[-ρ, ρ]`. -/
def clampF (ρ t : ℝ) : ℝ := max (-ρ) (min t ρ)

lemma clampF_lip (ρ a b : ℝ) : |clampF ρ a - clampF ρ b| ≤ |a - b| := by
  unfold clampF
  rw [abs_le]
  constructor <;> (simp only [max_def, min_def]; split_ifs <;> cases abs_cases (a - b) <;> linarith)

lemma clampF_abs_le {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) : |clampF ρ t| ≤ ρ := by
  unfold clampF
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

lemma clampF_of_abs_le {ρ t : ℝ} (ht : |t| ≤ ρ) : clampF ρ t = t := by
  unfold clampF
  have := abs_le.1 ht
  rw [min_eq_left this.2, max_eq_right this.1]

lemma clampF_zero {ρ : ℝ} (hρ : 0 ≤ ρ) : clampF ρ 0 = 0 :=
  clampF_of_abs_le (by simpa using hρ)

lemma rhoF_mul_sum_cellC {L : ℕ} (hL : 1 ≤ L) (j : ℕ) :
    rhoF L * ∑ i ∈ range (2 * L), cellC L j i ≤ 1 / 2 := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have h := sum_cellC hL j
  have h1 : rhoF L * ∑ i ∈ range (2 * L), cellC L j i ≤
      rhoF L * (35 * ((2 * L : ℕ) : ℝ) / 24 + 3 * π * L) :=
    mul_le_mul_of_nonneg_left h (rhoF_pos hL).le
  have h2 : rhoF L * (35 * ((2 * L : ℕ) : ℝ) / 24 + 3 * π * L) = 35 / 384 + 3 * π / 32 := by
    unfold rhoF; push_cast; field_simp; ring
  rw [h2] at h1
  linarith [Real.pi_lt_d2]

/-- The angle-shift map on the cube, composed with the clamp. -/
noncomputable def shiftMap (L : ℕ) (b : ℕ → ℝ) (h : Fin (2 * L) → ℝ) : Fin (2 * L) → ℝ :=
  fun j => b j + ∑ i : Fin (2 * L), psiK L j (midAngle (2 * L) i) (clampF (rhoF L) (h i))

lemma shiftMap_contracting {L : ℕ} (hL : 1 ≤ L) (b : ℕ → ℝ) :
    ContractingWith (1 / 2 : NNReal) (shiftMap L b) := by
  refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun h h' => ?_
  have hK : (((1 / 2 : NNReal)) : ℝ) = 1 / 2 := by norm_num
  rw [hK]
  have hD : 0 ≤ dist h h' := dist_nonneg
  rw [dist_pi_le_iff (by positivity)]
  intro j
  rw [Real.dist_eq]
  simp only [shiftMap, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  have hρ := (rhoF_pos hL).le
  calc |∑ i : Fin (2 * L), (psiK L j (midAngle (2 * L) i) (clampF (rhoF L) (h i)) -
        psiK L j (midAngle (2 * L) i) (clampF (rhoF L) (h' i)))|
      ≤ ∑ i : Fin (2 * L), |psiK L j (midAngle (2 * L) i) (clampF (rhoF L) (h i)) -
        psiK L j (midAngle (2 * L) i) (clampF (rhoF L) (h' i))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (2 * L), rhoF L * cellC L j i * dist h h' := by
        refine sum_le_sum fun i _ => ?_
        refine (psiK_lip hL j i (clampF_abs_le hρ _) (clampF_abs_le hρ _)).trans ?_
        refine mul_le_mul_of_nonneg_left ((clampF_lip _ _ _).trans ?_)
          (mul_nonneg hρ (cellC_nonneg hL j i))
        rw [← Real.dist_eq]
        exact dist_le_pi_dist h h' i
    _ = (rhoF L * ∑ i ∈ range (2 * L), cellC L j i) * dist h h' := by
        rw [← sum_mul, ← mul_sum, Fin.sum_univ_eq_sum_range (fun i => cellC L j i) (2 * L)]
    _ ≤ 1 / 2 * dist h h' := mul_le_mul_of_nonneg_right (rhoF_mul_sum_cellC hL j) hD

/-- The angle-shift equation has a solution in the cube when `|b_k| ≤ ρ/2`. -/
lemma exists_filtered_shift {L : ℕ} (hL : 1 ≤ L) (b : ℕ → ℝ) (hb : ∀ k < 2 * L, |b k| ≤ rhoF L / 2) :
    ∃ H : ℕ → ℝ, (∀ k < 2 * L, |H k| ≤ rhoF L) ∧
      ∀ j < 2 * L, H j = b j + ∑ i ∈ range (2 * L), psiK L j (midAngle (2 * L) i) (H i) := by
  have hc := shiftMap_contracting hL b
  obtain ⟨y, hy, -⟩ := hc.exists_fixedPoint (0 : Fin (2 * L) → ℝ) (edist_ne_top _ _)
  have hρ := (rhoF_pos hL).le
  have hfix : ∀ j : Fin (2 * L), y j = b j +
      ∑ i : Fin (2 * L), psiK L j (midAngle (2 * L) i) (clampF (rhoF L) (y i)) := fun j =>
    (congrFun hy j).symm
  have hbound : ∀ j : Fin (2 * L), |y j| ≤ rhoF L := by
    intro j
    rw [hfix j]
    have hsum : |∑ i : Fin (2 * L), psiK L j (midAngle (2 * L) i) (clampF (rhoF L) (y i))| ≤
        rhoF L / 2 := by
      calc _ ≤ ∑ i : Fin (2 * L), |psiK L j (midAngle (2 * L) i) (clampF (rhoF L) (y i))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (2 * L), rhoF L * cellC L j i * rhoF L := by
            refine sum_le_sum fun i _ => ?_
            have := psiK_lip hL j i (clampF_abs_le hρ (y i)) (t' := 0) (by simpa using hρ)
            rw [psiK_zero, sub_zero, sub_zero] at this
            refine this.trans ?_
            exact mul_le_mul_of_nonneg_left (clampF_abs_le hρ _)
              (mul_nonneg hρ (cellC_nonneg hL j i))
        _ = (rhoF L * ∑ i ∈ range (2 * L), cellC L j i) * rhoF L := by
            rw [← sum_mul, ← mul_sum, Fin.sum_univ_eq_sum_range (fun i => cellC L j i) (2 * L)]
        _ ≤ 1 / 2 * rhoF L := mul_le_mul_of_nonneg_right (rhoF_mul_sum_cellC hL j) hρ
        _ = rhoF L / 2 := by ring
    calc |b j + ∑ i : Fin (2 * L), psiK L j (midAngle (2 * L) i) (clampF (rhoF L) (y i))|
        ≤ |b j| + |∑ i : Fin (2 * L), psiK L j (midAngle (2 * L) i) (clampF (rhoF L) (y i))| :=
          abs_add_le _ _
      _ ≤ rhoF L / 2 + rhoF L / 2 := add_le_add (hb j j.2) hsum
      _ = rhoF L := by ring
  refine ⟨fun k => if hk : k < 2 * L then y ⟨k, hk⟩ else 0, fun k hk => ?_, fun j hj => ?_⟩
  · simpa [hk] using hbound ⟨k, hk⟩
  · simp only [hj, dite_true]
    rw [hfix ⟨j, hj⟩]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun i => psiK L j (midAngle (2 * L) i)
      (if hk : i < 2 * L then y ⟨i, hk⟩ else 0)) (2 * L)]
    refine sum_congr rfl fun i _ => ?_
    simp [clampF_of_abs_le (hbound i)]

/-- The fixed-point equation gives the exact moment identity
`(1/m) ∑_i [cos(m(θ_i+H_i)) - cos(mθ_i)] = -∑_j sin(mθ_j) b_j` for `1 ≤ m ≤ L`. -/
lemma filtered_moment_identity {L : ℕ} (hL : 1 ≤ L) (b H : ℕ → ℝ)
    (hfix : ∀ j < 2 * L, H j = b j + ∑ i ∈ range (2 * L), psiK L j (midAngle (2 * L) i) (H i))
    {m : ℕ} (hm1 : 1 ≤ m) (hmL : m ≤ L) :
    (∑ i ∈ range (2 * L), (cos ((m : ℝ) * (midAngle (2 * L) i + H i)) -
        cos ((m : ℝ) * midAngle (2 * L) i))) / m =
      -∑ j ∈ range (2 * L), sin ((m : ℝ) * midAngle (2 * L) j) * b j := by
  have hmr : (m : ℝ) ≠ 0 := by positivity
  have e1 : ∑ j ∈ range (2 * L), sin ((m : ℝ) * midAngle (2 * L) j) * H j =
      ∑ j ∈ range (2 * L), sin ((m : ℝ) * midAngle (2 * L) j) * b j +
        ∑ i ∈ range (2 * L), ∑ j ∈ range (2 * L),
          sin ((m : ℝ) * midAngle (2 * L) j) * (psiK L j (midAngle (2 * L) i) (H i)) := by
    calc ∑ j ∈ range (2 * L), sin ((m : ℝ) * midAngle (2 * L) j) * H j
        = ∑ j ∈ range (2 * L), sin ((m : ℝ) * midAngle (2 * L) j) *
            (b j + ∑ i ∈ range (2 * L), psiK L j (midAngle (2 * L) i) (H i)) :=
          sum_congr rfl fun j hj => by rw [← hfix j (mem_range.1 hj)]
      _ = ∑ j ∈ range (2 * L), (sin ((m : ℝ) * midAngle (2 * L) j) * b j +
            ∑ i ∈ range (2 * L), sin ((m : ℝ) * midAngle (2 * L) j) *
              psiK L j (midAngle (2 * L) i) (H i)) :=
          sum_congr rfl fun j _ => by rw [mul_add, mul_sum]
      _ = _ := by rw [sum_add_distrib, sum_comm (f := fun j i => sin ((m : ℝ) * midAngle (2 * L) j) *
            psiK L j (midAngle (2 * L) i) (H i))]
  have e2 : ∀ i ∈ range (2 * L), ∑ j ∈ range (2 * L),
      sin ((m : ℝ) * midAngle (2 * L) j) * (psiK L j (midAngle (2 * L) i) (H i)) =
      (cos ((m : ℝ) * (midAngle (2 * L) i + H i)) - cos ((m : ℝ) * midAngle (2 * L) i)) / m +
        H i * sin ((m : ℝ) * midAngle (2 * L) i) := by
    intro i _
    rw [sum_sin_psiK hL hm1 hmL]
    field_simp
  rw [sum_congr rfl e2, sum_add_distrib, ← sum_div] at e1
  have e3 : ∑ j ∈ range (2 * L), sin ((m : ℝ) * midAngle (2 * L) j) * H j =
      ∑ i ∈ range (2 * L), H i * sin ((m : ℝ) * midAngle (2 * L) i) :=
    sum_congr rfl fun j _ => mul_comm _ _
  rw [e3] at e1
  linarith

/-- The `L¹` bound for the rounding defect against the kernel:
`|∑_i S_i (𝒦_k(α_{i+1}) - 𝒦_k(α_i))| ≤ ∫_0^π |K_k| ≤ 3π/n`. -/
lemma defect_kernel_bound {L : ℕ} (hL : 1 ≤ L) (Ld : ℕ) (α S : ℕ → ℝ)
    (hα : ∀ i ≤ Ld, α i ∈ Set.Icc (0 : ℝ) π) (hmono : ∀ i < Ld, α i ≤ α (i + 1))
    (hS : ∀ i < Ld, 0 ≤ S i ∧ S i < 1) (k : ℕ) :
    |∑ i ∈ range Ld, S i * (kKint L k (α (i + 1)) - kKint L k (α i))| ≤
      3 * π / ((2 * L : ℕ) : ℝ) := by
  have hint : ∀ i, i < Ld → kKint L k (α (i + 1)) - kKint L k (α i) =
      ∫ x in α i..α (i + 1), kK L k x := by
    intro i _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_kKint L k x)
      ((continuous_kK L k).intervalIntegrable _ _)]
  have h1 : ∀ i ∈ range Ld, |S i * (kKint L k (α (i + 1)) - kKint L k (α i))| ≤
      ∫ x in α i..α (i + 1), |kK L k x| := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [hint i hi', abs_mul, abs_of_nonneg (hS i hi').1]
    calc S i * |∫ x in α i..α (i + 1), kK L k x| ≤ 1 * |∫ x in α i..α (i + 1), kK L k x| :=
          mul_le_mul_of_nonneg_right (hS i hi').2.le (abs_nonneg _)
      _ ≤ ∫ x in α i..α (i + 1), |kK L k x| := by
          rw [one_mul]; exact intervalIntegral.abs_integral_le_integral_abs (hmono i hi')
  have h0L : ∀ n ≤ Ld, α 0 ≤ α n := by
    intro n hn
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (ih (by omega)).trans (hmono n (by omega))
  calc |∑ i ∈ range Ld, S i * (kKint L k (α (i + 1)) - kKint L k (α i))|
      ≤ ∑ i ∈ range Ld, |S i * (kKint L k (α (i + 1)) - kKint L k (α i))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range Ld, ∫ x in α i..α (i + 1), |kK L k x| := sum_le_sum h1
    _ = ∫ x in α 0..α Ld, |kK L k x| :=
        intervalIntegral.sum_integral_adjacent_intervals (f := fun x => |kK L k x|)
          (fun i _ => (continuous_kK L k).abs.intervalIntegrable _ _)
    _ ≤ ∫ x in (0 : ℝ)..π, |kK L k x| :=
        intervalIntegral.integral_mono_interval (hα 0 (Nat.zero_le _)).1 (h0L Ld le_rfl)
          (hα Ld le_rfl).2 (Filter.Eventually.of_forall fun x => abs_nonneg _)
          ((continuous_kK L k).abs.intervalIntegrable _ _)
    _ ≤ 3 * π / ((2 * L : ℕ) : ℝ) := integral_abs_kK hL k

/-- **The filtered correction** (`CFT/modular_bootstrap/paper/integrality.tex`, Lemma INT-M
`int:cheb`, "Filtered right inverse"): on the midpoint grid of size `n = 2(M+1)`, `R ≥ 320` units per
site (the paper's `R = ⌊2W_0/n²⌋ ≥ 320`) repair every rounding defect `Δ_m = ∑_i S_i (cos(mα_i) -
cos(mα_{i+1}))` (`int:defect-ibp`) by an angle shift `h` of the grid, exactly:
`∑_j [cos(m(θ_j + h_j)) - cos(mθ_j)] = Δ_m / R` for `1 ≤ m ≤ M`.  Constants as in the paper
(`c = 1/16`, `R ≥ 96π`).  The proof follows the paper, with the `L¹` norms of `V_L'`, `V_L''`
obtained from the Fejér factorisation by an AM-GM bound (`FejerKernel`), and the contraction
mapping theorem applied to the clamped map on `Fin n → ℝ`; no bound on the shifted angles is needed
for `Corr`.  **Proved.** -/
theorem corr_filtered {M : ℕ} (hM : 1 ≤ M) {R : ℝ} (hR : 320 ≤ R) : Corr (2 * (M + 1)) M R := by
  intro Ld α S hα hmono hS
  have hL : 1 ≤ M + 1 := by omega
  have hRpos : 0 < R := by linarith
  have hn : (0 : ℝ) < ((2 * (M + 1) : ℕ) : ℝ) := by positivity
  set b : ℕ → ℝ := fun k => -(1 / R) * ∑ i ∈ range Ld,
    S i * (kKint (M + 1) k (α (i + 1)) - kKint (M + 1) k (α i)) with hb
  have hbb : ∀ k < 2 * (M + 1), |b k| ≤ rhoF (M + 1) / 2 := by
    intro k _
    have h := defect_kernel_bound hL Ld α S hα hmono hS k
    simp only [hb, abs_mul, abs_neg]
    rw [abs_of_pos (by positivity : 0 < 1 / R)]
    have hpi : 96 * π ≤ R := by linarith [Real.pi_lt_d2]
    calc 1 / R * |∑ i ∈ range Ld, S i * (kKint (M + 1) k (α (i + 1)) - kKint (M + 1) k (α i))|
        ≤ 1 / R * (3 * π / ((2 * (M + 1) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ rhoF (M + 1) / 2 := by
          unfold rhoF
          rw [show 1 / R * (3 * π / ((2 * (M + 1) : ℕ) : ℝ)) = 3 * π / (R * ((2 * (M + 1) : ℕ) : ℝ)) by
            field_simp, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right hpi hn.le]
  obtain ⟨H, -, hH⟩ := exists_filtered_shift hL b hbb
  refine ⟨H, fun m hm1 hmM => ?_⟩
  have hid := filtered_moment_identity hL b H hH hm1 (by omega : m ≤ M + 1)
  have hmr : (m : ℝ) ≠ 0 := by positivity
  have hinner : ∀ i : ℕ, ∑ j ∈ range (2 * (M + 1)), sin ((m : ℝ) * midAngle (2 * (M + 1)) j) *
      (kKint (M + 1) j (α (i + 1)) - kKint (M + 1) j (α i)) =
      (cos ((m : ℝ) * α i) - cos ((m : ℝ) * α (i + 1))) / m := by
    intro i
    simp_rw [mul_sub]
    rw [sum_sub_distrib, sum_sin_kKint hL hm1 (by omega : m ≤ M + 1),
      sum_sin_kKint hL hm1 (by omega : m ≤ M + 1)]
    ring
  have hbsum : ∑ j ∈ range (2 * (M + 1)), sin ((m : ℝ) * midAngle (2 * (M + 1)) j) * b j =
      -(1 / R) * ∑ i ∈ range Ld, S i * ((cos ((m : ℝ) * α i) - cos ((m : ℝ) * α (i + 1))) / m) := by
    have e1 : ∀ j ∈ range (2 * (M + 1)), sin ((m : ℝ) * midAngle (2 * (M + 1)) j) * b j =
        -(1 / R) * ∑ i ∈ range Ld, S i * (sin ((m : ℝ) * midAngle (2 * (M + 1)) j) *
          (kKint (M + 1) j (α (i + 1)) - kKint (M + 1) j (α i))) := by
      intro j _
      simp only [hb]
      calc sin ((m : ℝ) * midAngle (2 * (M + 1)) j) * (-(1 / R) * ∑ i ∈ range Ld,
            S i * (kKint (M + 1) j (α (i + 1)) - kKint (M + 1) j (α i)))
          = -(1 / R) * (sin ((m : ℝ) * midAngle (2 * (M + 1)) j) * ∑ i ∈ range Ld,
            S i * (kKint (M + 1) j (α (i + 1)) - kKint (M + 1) j (α i))) := by ring
        _ = -(1 / R) * ∑ i ∈ range Ld, sin ((m : ℝ) * midAngle (2 * (M + 1)) j) *
            (S i * (kKint (M + 1) j (α (i + 1)) - kKint (M + 1) j (α i))) := by rw [mul_sum]
        _ = _ := by
          congr 1
          exact sum_congr rfl fun i _ => by ring
    rw [sum_congr rfl e1, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, hinner]
  have hS' : ∑ i ∈ range Ld, S i * ((cos ((m : ℝ) * α i) - cos ((m : ℝ) * α (i + 1))) / m) =
      (∑ i ∈ range Ld, S i * (cos ((m : ℝ) * α i) - cos ((m : ℝ) * α (i + 1)))) / m := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [hbsum, hS'] at hid
  set A := ∑ j ∈ range (2 * (M + 1)), (cos ((m : ℝ) * (midAngle (2 * (M + 1)) j + H j)) -
    cos ((m : ℝ) * midAngle (2 * (M + 1)) j)) with hA
  set D := ∑ i ∈ range Ld, S i * (cos ((m : ℝ) * α i) - cos ((m : ℝ) * α (i + 1))) with hD
  have hA' : A = (1 / R) * D := by
    have h2 : A / m = (1 / R) * (D / m) := by rw [hid]; ring
    field_simp at h2
    calc A = A * R / R := by field_simp
      _ = D / R := by rw [h2]
      _ = (1 / R) * D := by ring
  exact hA'

/-- info: 'FormalResearch.ModularBootstrap.Integrality.corr_filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms corr_filtered

end FormalResearch.ModularBootstrap.Integrality
