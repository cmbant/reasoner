module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperBevenClause
public import FormalResearch.ModularBootstrap.FiveTerm.UpperPsiUp

/-!
# The `B0ev` clause of `C_pre` at `â = a + c'^{-1} ψ^up_δ(a)`, `a < 0` side (C11 (2), `cts:regI-vdC`)

`C_pre(x) = 2√(2/(3x)) B_e(-â; a)` (`B_e = B_even`); the clause of `E4` compares it with `2√(2/(3x)) Re B_{0,ev}(-a; a)`.
Here the phase `ψ` of the amplitude split is the saddle-linear coefficient `ψ^up_δ(a)` (`psiUp`), so that
* `|ψ^up_δ - ψ_0| ≤ C δ` (`psiUp_spec`) makes the saddle phase `Θ = C δ + M`, `M = sup‖F‖ ≤ C λ` (`upperCfu_comb_data`), and
  `upperCfu_Be_B0ev_clause` gives `|Re B_e(-a) - B_{0,ev}(-a; a)| ≤ |B_{0,ev}|(C δ + 1/k + M²)`;
* the shift `â - a = c'^{-1} ψ^up_δ(a)` costs `|B_e(-â) - B_e(-a)| ≤ (4K/r²)|â - a|` by the Cauchy bound on `B_e`.

The result is stated in the amplitude-split form (`a`, `δ`, `k`, `c`, `M`, `F` free); the instantiation `a = a(x)`,
`k = 4π c' x/3`, `δ = δ(c')`, `F = Φ̃` (`upperCfu_comb_data`), `M = C λ` is a corollary once `E0` identifies `a(x)`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- Cauchy-bound Lipschitz estimate on the inner half disc: `f` holomorphic on `ball 0 ρ` with `‖f‖ ≤ K` satisfies
`‖f p - f q‖ ≤ (4K/ρ) ‖p - q‖` for `‖p‖, ‖q‖ ≤ ρ/2`. -/
lemma norm_sub_le_of_ball {f : ℂ → ℂ} {ρ K : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ f (ball (0 : ℂ) ρ))
    (hK : ∀ z ∈ ball (0 : ℂ) ρ, ‖f z‖ ≤ K) {p q : ℂ} (hp : ‖p‖ ≤ ρ / 2) (hq : ‖q‖ ≤ ρ / 2) :
    ‖f p - f q‖ ≤ 4 * K / ρ * ‖p - q‖ := by
  have hsub : ∀ z ∈ closedBall (0 : ℂ) (ρ / 2), closedBall z (ρ / 4) ⊆ ball (0 : ℂ) ρ := by
    intro z hz w hw
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < ρ := by linarith
  have hderiv : ∀ z ∈ closedBall (0 : ℂ) (ρ / 2), ‖deriv f z‖ ≤ 4 * K / ρ := by
    intro z hz
    have h4 : 0 < ρ / 4 := by positivity
    have hdc : DiffContOnCl ℂ f (ball z (ρ / 4)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball z h4.ne']
      exact hd.mono (hsub z hz)
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h4 hdc
      (fun w hw => hK w (hsub z hz (sphere_subset_closedBall hw)))
    calc ‖deriv f z‖ ≤ K / (ρ / 4) := this
      _ = 4 * K / ρ := by field_simp
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) (ρ / 2), DifferentiableAt ℂ f z := by
    intro z hz
    exact hd.differentiableAt (isOpen_ball.mem_nhds (by
      have := hsub z hz (mem_closedBall_self (by positivity : (0 : ℝ) ≤ ρ / 4))
      exact this))
  have := (convex_closedBall (0 : ℂ) (ρ / 2)).norm_image_sub_le_of_norm_deriv_le hdiff hderiv
    (mem_closedBall_zero_iff.mpr hq) (mem_closedBall_zero_iff.mpr hp)
  exact this

/-- The saddle-linear phase is bounded near `a = 0`: `|ψ^up_δ(a)| ≤ Ψ` for `a < 0` small and `δ < 1`. -/
lemma psiUp_bounded : ∃ a₂ Ψ : ℝ, 0 < a₂ ∧ 0 ≤ Ψ ∧ ∀ δ a : ℝ, 0 < δ → δ < 1 → -a₂ < a → a < 0 →
    |psiUp δ a| ≤ Ψ := by
  obtain ⟨a₁, C, ha₁, hC, hps⟩ := psiUp_spec
  obtain ⟨a₂, ha₂, hψ⟩ := Metric.continuousAt_iff.mp virPsi0_continuousAt 1 one_pos
  refine ⟨min a₁ a₂, ‖virPsi 0 0‖ + 1 + C, lt_min ha₁ ha₂, by positivity, ?_⟩
  intro δ a hδ0 hδ1 ha hneg
  have ha1 : -a₁ < a := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ha
  have ha2' : -a₂ < a := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ha
  obtain ⟨-, h0, h1⟩ := hps δ a hδ0 hδ1 ha1 hneg
  have hd : dist (virPsi 0 (a : ℂ)) (virPsi 0 0) < 1 := by
    apply hψ
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨ha2', by linarith⟩
  have hre : |(virPsi 0 (a : ℂ)).re| ≤ ‖virPsi 0 0‖ + 1 := by
    have h1 := Complex.abs_re_le_norm (virPsi 0 (a : ℂ))
    have h2 : ‖virPsi 0 (a : ℂ)‖ ≤ ‖virPsi 0 0‖ + 1 := by
      have := norm_le_of_mem_closedBall (le_of_lt (show dist (virPsi 0 (a : ℂ)) (virPsi 0 0) < 1 from hd))
      linarith [norm_sub_norm_le (virPsi 0 (a : ℂ)) (virPsi 0 0), dist_eq_norm (virPsi 0 (a : ℂ)) (virPsi 0 0)]
    linarith
  rw [abs_le] at hre ⊢
  constructor <;> nlinarith [hre.1, hre.2, h0, h1, mul_le_mul_of_nonneg_left hδ1.le hC.le]

/-- The saddle-linear phase is bounded by `Ψ` near `a = 0` (`δ < 1`): the form in which the constant `Ψ` of
`upperCfu_Cpre_clause_neg` is exported, so that a holomorphic phase on a disc need only be bounded by `Ψ` along the real
axis (where it is `ψ^up_δ`) for the clause to apply. -/
def PsiUpBdd (Ψ : ℝ) : Prop :=
  ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ δ a : ℝ, 0 < δ → δ < 1 → -a₂ < a → a < 0 → |psiUp δ a| ≤ Ψ

/-- **The `B0ev` clause of `C_pre` at `â`, `a < 0` side** (C11 (2), `cts:regI-vdC`; `E4`, clause
`|C_pre - 2√(2/(3x)) Re B_{0,ev}(-a;a)| ≤ C(δ + c⁻¹)(…)` before dividing by `|B_{0,ev}|`).  For `a < 0` small, the amplitude
split of `upperCfu_amplitude_split` with phase `ψ = ψ^up_δ(a)` (`psiUp`) and a comb remainder `F` (hypotheses of
`upperCfu_comb_data`: Hermitian, purely imaginary on `E_+`, `‖F‖ ≤ M`) satisfies, at `â = a + ψ/c`,
`|Re B_e(-â) - Re B_{0,ev}(-a; a)| ≤ |B_{0,ev}(-a;a)| (C₂ δ + 1/k + M²) + K₁ e^M / c`, and `B_{0,ev}(-a;a)` is real.
With `M = O(λ) = O(c^{-2/3})`, `k = 4π c x/3`: the right side is `O((δ + c⁻¹)|B_{0,ev}|) + O(c⁻¹)`.  The relative form
needs `|B_{0,ev}(-a;a)| ≥ b₀ > 0` (not proved here: it is the nonvanishing of the removable limit `B_0(0;0)`).
Class: proved; no input beyond the stated hypotheses. -/
theorem upperCfu_Cpre_clause_neg :
    ∃ r m δ₀ a₀ Ψ C₂ K₀ K₁ : ℝ, 0 < r ∧ 0 < m ∧ 0 < δ₀ ∧ 0 < a₀ ∧ 0 ≤ Ψ ∧ PsiUpBdd Ψ ∧ 0 < C₂ ∧ 0 < K₀ ∧ 0 ≤ K₁ ∧
      ∀ (a δ k c M : ℝ) (F : ℂ → ℂ), a < 0 → |a| < a₀ → 0 < δ → δ < δ₀ → etaDelta δ < m * r → 0 < k →
        0 < c → 4 * Ψ ≤ c * r ^ 2 → M ≤ 1 / 2 →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
        (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
        0 < sigmaDelta δ a ∧ ∃ B Be Bo : ℂ → ℂ, DifferentiableOn ℂ B (ball (0 : ℂ) r) ∧
          DifferentiableOn ℂ Be (ball (0 : ℂ) (r ^ 2)) ∧ DifferentiableOn ℂ Bo (ball (0 : ℂ) (r ^ 2)) ∧
          (∀ s : ℂ, B s = Be (s ^ 2) + Complex.I * s * Bo (s ^ 2)) ∧
          (∀ s : ℝ, (s : ℂ) ∈ ball (0 : ℂ) r →
            B s * ((s : ℂ) + sigmaDelta δ a * Complex.I) ^ (-(1 / 2 : ℂ)) =
              starRingEnd ℂ (upperAmp δ F k (virV s (a : ℂ) + Complex.I / 2)) *
                deriv (fun t => virV t (a : ℂ)) s * Complex.exp (-(Complex.I * psiUp δ a * s))) ∧
          (∀ q ∈ ball (0 : ℂ) (r ^ 2), ‖Be q‖ ≤ K₀ * Real.exp M) ∧
          (B0ev (-(a : ℂ)) (a : ℂ)).im = 0 ∧
          |(Be (-(((a + psiUp δ a / c : ℝ)) : ℂ))).re - (B0ev (-(a : ℂ)) (a : ℂ)).re| ≤
            ‖B0ev (-(a : ℂ)) (a : ℂ)‖ * (C₂ * δ + 1 / k + M ^ 2) + K₁ * Real.exp M / c := by
  obtain ⟨r, m0, δ0, a0, C0, C1, hr, hm0, hδ0, ha0, hC0, hC1, hcl⟩ := upperCfu_Be_B0ev_clause
  obtain ⟨r3, m3, δ3, C3, hr3, hm3, hδ3, hC3, hfac⟩ := upperCfu_amplitude_factor
  obtain ⟨a₁, Cψ, ha₁, hCψ, hps⟩ := psiUp_spec
  obtain ⟨a₂, Ψ, ha₂, hΨ, hpb⟩ := psiUp_bounded
  obtain ⟨ε, hε, hsad⟩ := Metric.eventually_nhds_iff.mp saddle_data
  have hr2 : 0 < r ^ 2 / 4 := by positivity
  refine ⟨r, min m0 (m3 * r3 / r), min (min δ0 δ3) (min (1 / 2) (1 / (2 * Cψ))),
    min (min a0 a₁) (min (min a₂ ε) (min (min r3 (r3 ^ 2)) (min (r ^ 2 / 4) 1))), Ψ, 2 * C1 + Cψ,
    C0 * Real.exp (Ψ * r), 4 * (C0 * Real.exp (Ψ * r)) * Ψ / r ^ 2, hr,
    lt_min hm0 (by positivity), lt_min (lt_min hδ0 hδ3) (lt_min (by norm_num) (by positivity)),
    lt_min (lt_min ha0 ha₁) (lt_min (lt_min ha₂ hε) (lt_min (lt_min hr3 (by positivity))
      (lt_min hr2 one_pos))), hΨ, ⟨a₂, ha₂, hpb⟩, by positivity, by positivity, by positivity, ?_⟩
  intro a δ k c M F ha ha0' hδ hδ₀ hη hk hc hΨc hM hFd hFb hFh hFre
  -- unpack the smallness hypotheses
  have hmr0 : (min m0 (m3 * r3 / r)) * r ≤ m0 * r :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
  have hmr3 : (min m0 (m3 * r3 / r)) * r ≤ m3 * r3 := by
    have : (min m0 (m3 * r3 / r)) ≤ m3 * r3 / r := min_le_right _ _
    calc (min m0 (m3 * r3 / r)) * r ≤ (m3 * r3 / r) * r := mul_le_mul_of_nonneg_right this hr.le
      _ = m3 * r3 := by field_simp
  have hη0 : etaDelta δ < m0 * r := hη.trans_le hmr0
  have hη3 : etaDelta δ < m3 * r3 := hη.trans_le hmr3
  have hδ_0 : δ < δ0 := hδ₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_3 : δ < δ3 := hδ₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_half : δ < 1 / 2 := hδ₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_Cψ : δ < 1 / (2 * Cψ) := hδ₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hCδ : Cψ * δ < 1 / 2 := by
    have := mul_lt_mul_of_pos_left hδ_Cψ hCψ
    rwa [show Cψ * (1 / (2 * Cψ)) = 1 / 2 by field_simp] at this
  have hδ1 : δ < 1 := by linarith
  have ha_0 : |a| < a0 := ha0'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ha_1 : |a| < a₁ := ha0'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ha_2 : |a| < a₂ := ha0'.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have ha_ε : |a| < ε := ha0'.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have ha_r3 : |a| < r3 := ha0'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _))))
  have ha_r3s : |a| < r3 ^ 2 := ha0'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _))))
  have ha_r2 : |a| < r ^ 2 / 4 := ha0'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have ha_one : |a| < 1 := ha0'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hnega : -a₁ < a := by rw [abs_lt] at ha_1; exact ha_1.1
  have hnega2 : -a₂ < a := by rw [abs_lt] at ha_2; exact ha_2.1
  have hs0 : 0 < √(-a) := Real.sqrt_pos.mpr (by linarith)
  have hs1 : √(-a) < 1 := by
    rw [Real.sqrt_lt' one_pos]; rw [abs_of_neg ha] at ha_one; linarith
  have hsr3 : √(-a) < r3 := by
    rw [Real.sqrt_lt' hr3]; rw [abs_of_neg ha] at ha_r3s; linarith
  -- the phase
  obtain ⟨hψexp, hψ0, hψ1⟩ := hps δ a hδ hδ1 hnega ha
  have hψb : |psiUp δ a| ≤ Ψ := hpb δ a hδ hδ1 hnega2 ha
  -- saddle data
  obtain ⟨v, hv, hV, hθ, hexp, hψim⟩ := hsad (y := a) (by rw [Real.dist_eq, sub_zero]; exact ha_ε) ha
  have hsb3 : ((√(-a) : ℝ) : ℂ) ∈ ball (0 : ℂ) r3 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; exact hsr3
  obtain ⟨-, -, -, -, -, hVprop⟩ := hfac a δ k (psiUp δ a) M Ψ F ha_r3 hδ hδ_3 hη3 hk hψb hFd hFb
  obtain ⟨hVlt, -, -⟩ := hVprop (√(-a)) hsb3
  rw [hV, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv] at hVlt
  have hbmem : (v : ℂ) + Complex.I / 2 ∈ ball (Complex.I / 2) (1 / 32) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
    exact hVlt
  have hFim : |(F ((v : ℂ) + Complex.I / 2)).im| ≤ M :=
    (Complex.abs_im_le_norm _).trans (hFb _ hbmem)
  have hΘ : |√(-a) * ((virPsi 0 (a : ℂ)).re - psiUp δ a) - (F (virV (√(-a) : ℂ) (a : ℂ) + Complex.I / 2)).im| ≤
      Cψ * δ + M := by
    rw [hV]
    have h1 : |√(-a) * ((virPsi 0 (a : ℂ)).re - psiUp δ a)| ≤ Cψ * δ := by
      rw [abs_mul, abs_of_pos hs0]
      have : |(virPsi 0 (a : ℂ)).re - psiUp δ a| ≤ Cψ * δ := by
        rw [abs_sub_comm, abs_of_nonneg hψ0]; exact hψ1
      calc √(-a) * |(virPsi 0 (a : ℂ)).re - psiUp δ a| ≤ 1 * (Cψ * δ) :=
            mul_le_mul hs1.le this (abs_nonneg _) zero_le_one
        _ = Cψ * δ := one_mul _
    exact (abs_sub _ _).trans (by linarith)
  have hFre' : (F (virV (√(-a) : ℂ) (a : ℂ) + Complex.I / 2)).re = 0 := by
    rw [hV]; exact hFre v
  obtain ⟨hσ, B, Be, Bo, hBd, hBed, hBod, hBherm, hBsplit, hBeh, hBoh, hBeb, hBob, hrel, hreal, hineq⟩ :=
    hcl a δ k (psiUp δ a) M Ψ (Cψ * δ + M) F ha ha_0 hδ hδ_0 hη0 hk hψb hFd hFb hFh hFre' hΘ
  refine ⟨hσ, B, Be, Bo, hBd, hBed, hBod, hBsplit, hrel, ?_, hreal, ?_⟩
  · intro q hq
    refine (hBeb q hq).trans ?_
    have : C0 * Real.exp (M + Ψ * r) = C0 * Real.exp (Ψ * r) * Real.exp M := by
      rw [Real.exp_add]; ring
    exact this.le
  · have hMn : 0 ≤ M := (norm_nonneg _).trans (hFb (Complex.I / 2) (mem_ball_self (by norm_num)))
    have hc0 : 0 < c := hc
    have hâ : ‖-(((a + psiUp δ a / c : ℝ)) : ℂ)‖ ≤ r ^ 2 / 2 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |psiUp δ a / c| ≤ r ^ 2 / 4 := by
        rw [abs_div, abs_of_pos hc0, div_le_iff₀ hc0]; nlinarith [hψb, hΨc]
      calc |a + psiUp δ a / c| ≤ |a| + |psiUp δ a / c| := abs_add_le _ _
        _ ≤ r ^ 2 / 2 := by linarith
    have ha' : ‖-(a : ℂ)‖ ≤ r ^ 2 / 2 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hlip := norm_sub_le_of_ball (by positivity : (0 : ℝ) < r ^ 2) hBed hBeb hâ ha'
    have hdiff : ‖(-(((a + psiUp δ a / c : ℝ)) : ℂ)) - (-(a : ℂ))‖ ≤ Ψ / c := by
      have : (-(((a + psiUp δ a / c : ℝ)) : ℂ)) - (-(a : ℂ)) = -((psiUp δ a / c : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hc0]
      exact div_le_div_of_nonneg_right hψb hc0.le
    have hre : |(Be (-(((a + psiUp δ a / c : ℝ)) : ℂ))).re - (Be (-(a : ℂ))).re| ≤
        4 * (C0 * Real.exp (M + Ψ * r)) / r ^ 2 * (Ψ / c) := by
      calc _ ≤ ‖Be (-(((a + psiUp δ a / c : ℝ)) : ℂ)) - Be (-(a : ℂ))‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm
              (Be (-(((a + psiUp δ a / c : ℝ)) : ℂ)) - Be (-(a : ℂ)))
        _ ≤ 4 * (C0 * Real.exp (M + Ψ * r)) / r ^ 2 *
              ‖(-(((a + psiUp δ a / c : ℝ)) : ℂ)) - (-(a : ℂ))‖ := hlip
        _ ≤ 4 * (C0 * Real.exp (M + Ψ * r)) / r ^ 2 * (Ψ / c) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hshift : 4 * (C0 * Real.exp (M + Ψ * r)) / r ^ 2 * (Ψ / c) =
        4 * (C0 * Real.exp (Ψ * r)) * Ψ / r ^ 2 * Real.exp M / c := by
      rw [Real.exp_add]; field_simp
    have hΘsmall : (C1 * δ + 1 / (2 * k)) * (1 + (Cψ * δ + M)) + (Cψ * δ + M) ^ 2 / 2 ≤
        (2 * C1 + Cψ) * δ + 1 / k + M ^ 2 := by
      have hk' : 0 < 1 / (2 * k) := by positivity
      have hA : 0 ≤ C1 * δ + 1 / (2 * k) := by positivity
      have h1 : (C1 * δ + 1 / (2 * k)) * (1 + (Cψ * δ + M)) ≤ (C1 * δ + 1 / (2 * k)) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hA
      have hx : 0 ≤ Cψ * δ := by positivity
      have h2 : (Cψ * δ + M) ^ 2 / 2 ≤ Cψ * δ / 2 + M ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hCδ.le hx, sq_nonneg (Cψ * δ - M)]
      have h3 : 1 / (2 * k) * 2 = 1 / k := by field_simp
      have h4 : (C1 * δ + 1 / (2 * k)) * 2 = 2 * C1 * δ + 1 / k := by rw [← h3]; ring
      linarith only [h1, h2, h4, hx]
    have hmain : |(Be (-(a : ℂ))).re - (B0ev (-(a : ℂ)) (a : ℂ)).re| ≤
        ‖B0ev (-(a : ℂ)) (a : ℂ)‖ * ((2 * C1 + Cψ) * δ + 1 / k + M ^ 2) :=
      hineq.trans (mul_le_mul_of_nonneg_left hΘsmall (norm_nonneg _))
    calc _ ≤ |(Be (-(((a + psiUp δ a / c : ℝ)) : ℂ))).re - (Be (-(a : ℂ))).re| +
          |(Be (-(a : ℂ))).re - (B0ev (-(a : ℂ)) (a : ℂ)).re| := abs_sub_le _ _ _
      _ ≤ _ := by rw [hshift] at hre; linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_Cpre_clause_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_Cpre_clause_neg

end FormalResearch.ModularBootstrap.FiveTerm
