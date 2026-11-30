module

public import FormalResearch.Special.AiryAsymChi
public import FormalResearch.Special.AiryIdentities

/-!
# The Airy energy on the negative axis

`E(t) = Ai'(-t)² + t Ai(-t)²` satisfies `E' = Ai(-t)²`, and `π E(t) = √t + O(1/t)`.  Integrating the exact derivative
against the `u₁`-corrected asymptotic of `Ai(-t)` (DLMF 9.7.9 with the `5/72` term) shows that the oscillatory part is
`-cos((4/3)t^{3/2})/(4t) + O(t^{-5/2})`, hence
`|π(Ai'(-v)² + v Ai(-v)²) - √v| ≤ C (v^{-3/4} |Ai(-v)| + v^{-5/2})` for `v ≥ 1`
(`airy_energy_asymptotic`).  The proof works in the variable `s = √t`, in which every primitive is a polynomial in `s⁻¹`
times a trigonometric function of `(4/3) s³`.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.Special

/-- The energy `E(t) = Ai'(-t)² + t Ai(-t)²`. -/
noncomputable def airyEnergy (t : ℝ) : ℝ := airyAi' (-t) ^ 2 + t * airyAi (-t) ^ 2

theorem hasDerivAt_airyEnergy (t : ℝ) : HasDerivAt airyEnergy (airyAi (-t) ^ 2) t := by
  have h := (isAirySol_airyAi.hasDerivAt_energy (-t)).comp t (hasDerivAt_neg t)
  have h3 : HasDerivAt (fun x : ℝ => -((-x) * airyAi (-x) ^ 2 - airyAi' (-x) ^ 2))
      (-(airyAi (-t) ^ 2 * -1)) t := h.neg
  have he : airyEnergy = fun x : ℝ => -((-x) * airyAi (-x) ^ 2 - airyAi' (-x) ^ 2) := by
    funext x
    simp only [airyEnergy]
    ring
  rw [he]
  exact h3.congr_deriv (by ring)

/-! ### The asymptotics in the variable `s = √t` -/

private lemma sq_sq_rpow {s : ℝ} (hs : 0 < s) (a : ℝ) : (s ^ 2) ^ a = s ^ (2 * a) := by
  rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
  norm_num

private lemma sqrt_rpow_eq {s : ℝ} (hs : 0 < s) (n : ℕ) : s ^ (-(n : ℝ) / 2) = ((√s) ^ n)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_neg (by positivity)]
  congr 1
  ring

/-- DLMF 9.7.9 with the `5/72` term, at `y = s²`, in terms of `p = √s`. -/
theorem airyAi_neg_sq_asymptotic_p {s : ℝ} (hs : 0 < s) :
    |airyAi (-(s ^ 2)) - 1 / √π * (√s)⁻¹ *
        (Real.cos (2 / 3 * s ^ 3 - π / 4) +
          (5 / 72) / (2 / 3 * s ^ 3) * Real.sin (2 / 3 * s ^ 3 - π / 4))| ≤ 1 / 5 * ((√s) ^ 13)⁻¹ := by
  have h := airyAi_neg_asymptotic_u1 (y := s ^ 2) (by positivity)
  have e1 : (s ^ 2) ^ (-(1 / 4) : ℝ) = (√s)⁻¹ := by
    rw [sq_sq_rpow hs]
    have := sqrt_rpow_eq hs 1
    norm_num at this
    rw [show 2 * -(1 / 4 : ℝ) = -(1 / 2) by norm_num]
    exact this
  have e2 : (s ^ 2) ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [sq_sq_rpow hs, show 2 * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have e3 : (s ^ 2) ^ (-(13 / 4) : ℝ) = ((√s) ^ 13)⁻¹ := by
    rw [sq_sq_rpow hs]
    have := sqrt_rpow_eq hs 13
    norm_num at this
    rw [show 2 * -(13 / 4 : ℝ) = -(13 / 2) by norm_num]
    exact this
  rw [e1, e2, e3] at h
  exact h

/-- DLMF 9.7.9, first order, at `y = s²`. -/
theorem airyAi_neg_sq_first_p {s : ℝ} (hs : 0 < s) :
    |airyAi (-(s ^ 2)) - 1 / √π * (√s)⁻¹ * Real.cos (2 / 3 * s ^ 3 - π / 4)| ≤ 1 / 8 * ((√s) ^ 7)⁻¹ := by
  have h := airyAi_neg_asymptotic (y := s ^ 2) (by positivity)
  have e1 : (s ^ 2) ^ (-(1 / 4) : ℝ) = (√s)⁻¹ := by
    rw [sq_sq_rpow hs]
    have := sqrt_rpow_eq hs 1
    norm_num at this
    rw [show 2 * -(1 / 4 : ℝ) = -(1 / 2) by norm_num]
    exact this
  have e2 : (s ^ 2) ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [sq_sq_rpow hs, show 2 * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have e3 : (s ^ 2) ^ (-(7 / 4) : ℝ) = ((√s) ^ 7)⁻¹ := by
    rw [sq_sq_rpow hs]
    have := sqrt_rpow_eq hs 7
    norm_num at this
    rw [show 2 * -(7 / 4 : ℝ) = -(7 / 2) by norm_num]
    exact this
  rw [e1, e2, e3] at h
  exact h

/-- DLMF 9.7.10, first order, at `y = s²`. -/
theorem airyAi'_neg_sq_first_p {s : ℝ} (hs : 0 < s) :
    |airyAi' (-(s ^ 2)) - 1 / √π * √s * Real.sin (2 / 3 * s ^ 3 - π / 4)| ≤ 2 / 5 * ((√s) ^ 5)⁻¹ := by
  have h := airyAi'_neg_asymptotic (y := s ^ 2) (by positivity)
  have e1 : (s ^ 2) ^ (1 / 4 : ℝ) = √s := by
    rw [sq_sq_rpow hs, Real.sqrt_eq_rpow]
    norm_num
  have e2 : (s ^ 2) ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [sq_sq_rpow hs, show 2 * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have e3 : (s ^ 2) ^ (-(5 / 4) : ℝ) = ((√s) ^ 5)⁻¹ := by
    rw [sq_sq_rpow hs]
    have := sqrt_rpow_eq hs 5
    norm_num at this
    rw [show 2 * -(5 / 4 : ℝ) = -(5 / 2) by norm_num]
    exact this
  rw [e1, e2, e3] at h
  exact h

/-- The algebraic core of the remainder estimate for `E'` (with `q = p⁻¹ ∈ (0,1]`). -/
private lemma core_alg {q cs sn ρ s2 c2 : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hcs : |cs| ≤ 1)
    (hsn : |sn| ≤ 1) (hs2 : |s2| ≤ 1) (hc2 : cs ^ 2 = (1 + s2) / 2) (hsc : 2 * cs * sn = -c2)
    (hρ : |ρ| ≤ q ^ 12 / 5) :
    |2 * (cs + 5 / 48 * q ^ 6 * sn) ^ 2 + 4 * √π * (cs + 5 / 48 * q ^ 6 * sn) * ρ + 2 * π * ρ ^ 2 - 1 -
        (s2 - 5 / 24 * c2 * q ^ 6 + 85 / 96 * s2 * q ^ 12)| ≤ 5 * q ^ 12 := by
  have hq6 : q ^ 6 ≤ 1 := pow_le_one₀ hq0.le hq1
  have hq6' : 0 ≤ q ^ 6 := by positivity
  have hq12 : q ^ 12 = (q ^ 6) ^ 2 := by ring
  have hq24 : q ^ 24 ≤ q ^ 12 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
  have hπ : π < 3.15 := Real.pi_lt_d2
  have hsq : √π < 9 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith only [hπ]
  have hsq0 : 0 ≤ √π := Real.sqrt_nonneg _
  have e : 2 * (cs + 5 / 48 * q ^ 6 * sn) ^ 2 + 4 * √π * (cs + 5 / 48 * q ^ 6 * sn) * ρ + 2 * π * ρ ^ 2 - 1 -
        (s2 - 5 / 24 * c2 * q ^ 6 + 85 / 96 * s2 * q ^ 12) =
      2 * (5 / 48 * q ^ 6) ^ 2 * sn ^ 2 + 4 * √π * (cs + 5 / 48 * q ^ 6 * sn) * ρ + 2 * π * ρ ^ 2 -
        85 / 96 * s2 * q ^ 12 := by
    linear_combination 2 * hc2 + (5 / 24 * q ^ 6) * hsc
  rw [e]
  have h1 : |2 * (5 / 48 * q ^ 6) ^ 2 * sn ^ 2| ≤ (1 / 20) * q ^ 12 := by
    rw [abs_of_nonneg (by positivity)]
    have hsn2 : sn ^ 2 ≤ 1 := by nlinarith only [abs_le.mp hsn]
    have h0 : 0 ≤ 2 * (5 / 48 * q ^ 6) ^ 2 := by positivity
    calc 2 * (5 / 48 * q ^ 6) ^ 2 * sn ^ 2 ≤ 2 * (5 / 48 * q ^ 6) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hsn2 h0
      _ = 25 / 1152 * q ^ 12 := by rw [hq12]; ring
      _ ≤ _ := by nlinarith only [pow_nonneg hq0.le 12]
  have hu : |cs + 5 / 48 * q ^ 6 * sn| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 5 / 48 * q ^ 6)]
    nlinarith only [hcs, hsn, hq6, abs_nonneg sn]
  have h2 : |4 * √π * (cs + 5 / 48 * q ^ 6 * sn) * ρ| ≤ 3 * q ^ 12 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * √π)]
    have hρ0 : 0 ≤ |ρ| := abs_nonneg _
    have hu0 : 0 ≤ |cs + 5 / 48 * q ^ 6 * sn| := abs_nonneg _
    have hA : 4 * √π * |cs + 5 / 48 * q ^ 6 * sn| ≤ 4 * (9 / 5) * 2 := by
      have := mul_le_mul hsq.le hu hu0 (by norm_num : (0 : ℝ) ≤ 9 / 5)
      nlinarith only [this]
    calc 4 * √π * |cs + 5 / 48 * q ^ 6 * sn| * |ρ| ≤ (4 * (9 / 5) * 2) * (q ^ 12 / 5) :=
          mul_le_mul hA hρ (abs_nonneg _) (by norm_num)
      _ ≤ _ := by nlinarith only [pow_nonneg hq0.le 12]
  have h3 : |2 * π * ρ ^ 2| ≤ (1 / 2) * q ^ 12 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π), abs_pow]
    have : |ρ| ^ 2 ≤ (q ^ 12 / 5) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hρ 2
    have h24 : (q ^ 12 / 5) ^ 2 ≤ q ^ 12 / 25 := by
      have : (q ^ 12 / 5) ^ 2 = q ^ 24 / 25 := by ring
      rw [this]
      linarith only [hq24]
    nlinarith only [this, h24, hπ, pow_nonneg hq0.le 12, Real.pi_pos]
  have h4 : |85 / 96 * s2 * q ^ 12| ≤ (9 / 10) * q ^ 12 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ q ^ 12)]
    have h0 : 0 ≤ q ^ 12 := by positivity
    have : |(85 / 96 : ℝ)| * |s2| ≤ 85 / 96 * 1 := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 85 / 96)]
      exact mul_le_mul_of_nonneg_left hs2 (by norm_num)
    nlinarith only [this, h0]
  have a1 := abs_sub (2 * (5 / 48 * q ^ 6) ^ 2 * sn ^ 2 + 4 * √π * (cs + 5 / 48 * q ^ 6 * sn) * ρ +
    2 * π * ρ ^ 2) (85 / 96 * s2 * q ^ 12)
  have a2 := abs_add_three (2 * (5 / 48 * q ^ 6) ^ 2 * sn ^ 2)
    (4 * √π * (cs + 5 / 48 * q ^ 6 * sn) * ρ) (2 * π * ρ ^ 2)
  linarith only [a1, a2, h1, h2, h3, h4, pow_nonneg hq0.le 12]

/-- Pointwise remainder of `E'` against its oscillatory model, in `p = √s ≥ 1`. -/
private lemma phi_deriv_approx_p {p : ℝ} (hp : 1 ≤ p) :
    |2 * p ^ 2 * π * airyAi (-((p ^ 2) ^ 2)) ^ 2 - 1 -
        (Real.sin (4 / 3 * (p ^ 2) ^ 3) - 5 / 24 * Real.cos (4 / 3 * (p ^ 2) ^ 3) / (p ^ 2) ^ 3 +
          85 / 96 * Real.sin (4 / 3 * (p ^ 2) ^ 3) / (p ^ 2) ^ 6)| ≤ 5 / (p ^ 2) ^ 6 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hs0 : 0 < p ^ 2 := by positivity
  have h := airyAi_neg_sq_asymptotic_p hs0
  rw [Real.sqrt_sq hp0.le] at h
  set q : ℝ := p⁻¹ with hq
  have hq0 : 0 < q := inv_pos.mpr hp0
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ hp
  have hqp : q * p = 1 := inv_mul_cancel₀ hp0.ne'
  set θ : ℝ := 2 / 3 * (p ^ 2) ^ 3 - π / 4 with hθ
  have hph : 4 / 3 * (p ^ 2) ^ 3 = 2 * θ + π / 2 := by rw [hθ]; ring
  have hs2 : Real.sin (4 / 3 * (p ^ 2) ^ 3) = Real.cos (2 * θ) := by
    rw [hph, Real.sin_add_pi_div_two]
  have hc2 : Real.cos (4 / 3 * (p ^ 2) ^ 3) = -Real.sin (2 * θ) := by
    rw [hph, Real.cos_add_pi_div_two]
  have hε : (5 / 72) / (2 / 3 * (p ^ 2) ^ 3) = 5 / 48 * q ^ 6 := by
    rw [hq]; field_simp; ring
  rw [hε] at h
  set cs := Real.cos θ with hcs
  set sn := Real.sin θ with hsn
  set y := airyAi (-((p ^ 2) ^ 2)) with hy
  set ρ : ℝ := (y - 1 / √π * q * (cs + 5 / 48 * q ^ 6 * sn)) / q with hρ
  have hρb : |ρ| ≤ q ^ 12 / 5 := by
    rw [hρ, abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
    refine h.trans (le_of_eq ?_)
    rw [hq, inv_pow]
    field_simp
  have hyq : y = q * (1 / √π * (cs + 5 / 48 * q ^ 6 * sn) + ρ) := by
    rw [hρ]; field_simp; ring
  have hcore := core_alg (q := q) (cs := cs) (sn := sn) (ρ := ρ) (s2 := Real.cos (2 * θ))
    (c2 := -Real.sin (2 * θ)) hq0 hq1 (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
    (Real.abs_cos_le_one _) (by rw [hcs, Real.cos_sq θ]; ring)
    (by rw [hcs, hsn, Real.sin_two_mul]; ring) hρb
  have e1 : 1 / (p ^ 2) ^ 3 = q ^ 6 := by rw [hq, inv_pow]; field_simp
  have e2 : 1 / (p ^ 2) ^ 6 = q ^ 12 := by rw [hq, inv_pow]; field_simp
  have hπs : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have e3 : 2 * p ^ 2 * π * y ^ 2 =
      2 * (cs + 5 / 48 * q ^ 6 * sn) ^ 2 + 4 * √π * (cs + 5 / 48 * q ^ 6 * sn) * ρ + 2 * π * ρ ^ 2 := by
    have hsp : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [hyq]
    have hqp2 : p ^ 2 * q ^ 2 = 1 := by rw [← mul_pow, mul_comm, hqp]; norm_num
    have : 2 * p ^ 2 * π * (q * (1 / √π * (cs + 5 / 48 * q ^ 6 * sn) + ρ)) ^ 2 =
        2 * (p ^ 2 * q ^ 2) * (π * (1 / √π * (cs + 5 / 48 * q ^ 6 * sn) + ρ) ^ 2) := by ring
    rw [this, hqp2, mul_one]
    have key : ∀ (a : ℝ), a ≠ 0 → ∀ u ρ : ℝ,
        2 * 1 * (a ^ 2 * (1 / a * u + ρ) ^ 2) = 2 * u ^ 2 + 4 * a * u * ρ + 2 * a ^ 2 * ρ ^ 2 := by
      intro a ha u ρ
      field_simp
      ring
    have k2 := key (√π) hsp (cs + 5 / 48 * q ^ 6 * sn) ρ
    rw [Real.sq_sqrt Real.pi_pos.le] at k2
    linarith only [k2]
  rw [e3, div_eq_mul_one_div (5 : ℝ) ((p ^ 2) ^ 6), e2, div_eq_mul_one_div (5 / 24 * Real.cos (4 / 3 * (p ^ 2) ^ 3)),
    e1, hs2, hc2, div_eq_mul_one_div (85 / 96 * Real.cos (2 * θ)), e2]
  convert hcore using 3

private lemma phi_deriv_approx_s {s : ℝ} (hs : 1 ≤ s) :
    |2 * s * π * airyAi (-(s ^ 2)) ^ 2 - 1 -
        (Real.sin (4 / 3 * s ^ 3) - 5 / 24 * Real.cos (4 / 3 * s ^ 3) / s ^ 3 +
          85 / 96 * Real.sin (4 / 3 * s ^ 3) / s ^ 6)| ≤ 5 / s ^ 6 := by
  have h := phi_deriv_approx_p (Real.one_le_sqrt.mpr hs)
  rw [Real.sq_sqrt (by linarith only [hs])] at h
  exact h

/-- The oscillatory model `Ψ(s) = -cos((4/3)s³)/(4s²) - (17/96) sin((4/3)s³)/s⁵` of `π E(s²) - s`. -/
private noncomputable def PsiS (s : ℝ) : ℝ :=
  -Real.cos (4 / 3 * s ^ 3) / (4 * s ^ 2) - 17 / 96 * Real.sin (4 / 3 * s ^ 3) / s ^ 5

private lemma hasDerivAt_PsiS {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt PsiS (Real.sin (4 / 3 * s ^ 3) - 5 / 24 * Real.cos (4 / 3 * s ^ 3) / s ^ 3 +
      85 / 96 * Real.sin (4 / 3 * s ^ 3) / s ^ 6) s := by
  have hph : HasDerivAt (fun s : ℝ => 4 / 3 * s ^ 3) (4 * s ^ 2) s := by
    have h := (hasDerivAt_pow 3 s).const_mul (4 / 3)
    convert h using 1
    norm_num
    ring
  have h1 := (hph.cos.neg).div ((hasDerivAt_pow 2 s).const_mul 4) (by positivity)
  have h2 := (hph.sin.const_mul (17 / 96)).div (hasDerivAt_pow 5 s) (pow_ne_zero 5 hs)
  have h := h1.sub h2
  refine HasDerivAt.congr_deriv (f := PsiS) h ?_
  norm_num
  field_simp
  ring

private lemma abs_PsiS_le {s : ℝ} (hs : 1 ≤ s) : |PsiS s| ≤ 1 / s ^ 2 := by
  have hs0 : 0 < s := by linarith only [hs]
  have h2 : (0 : ℝ) < s ^ 2 := by positivity
  have h5 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs (by norm_num)
  have hc := Real.abs_cos_le_one (4 / 3 * s ^ 3)
  have hn := Real.abs_sin_le_one (4 / 3 * s ^ 3)
  unfold PsiS
  have t1 : |-Real.cos (4 / 3 * s ^ 3) / (4 * s ^ 2)| ≤ 1 / (4 * s ^ 2) := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 * s ^ 2)]
    exact div_le_div_of_nonneg_right hc (by positivity)
  have t2 : |17 / 96 * Real.sin (4 / 3 * s ^ 3) / s ^ 5| ≤ 17 / 96 / s ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < s ^ 5),
      abs_of_pos (by norm_num : (0 : ℝ) < 17 / 96)]
    calc 17 / 96 * |Real.sin (4 / 3 * s ^ 3)| / s ^ 5 ≤ 17 / 96 * 1 / s ^ 5 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (by positivity)
      _ ≤ 17 / 96 * 1 / s ^ 2 := div_le_div_of_nonneg_left (by norm_num) h2 h5
      _ = _ := by ring
  have := abs_sub (-Real.cos (4 / 3 * s ^ 3) / (4 * s ^ 2)) (17 / 96 * Real.sin (4 / 3 * s ^ 3) / s ^ 5)
  have e : 1 / (4 * s ^ 2) + 17 / 96 / s ^ 2 ≤ 1 / s ^ 2 := by
    rw [show 1 / (4 * s ^ 2) = (1 / 4) / s ^ 2 by field_simp, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) h2.le
  linarith only [this, t1, t2, e]

/-- `Φ(s) = π E(s²) - s`. -/
private noncomputable def PhiS (s : ℝ) : ℝ := π * airyEnergy (s ^ 2) - s

private lemma hasDerivAt_PhiS (s : ℝ) :
    HasDerivAt PhiS (2 * s * π * airyAi (-(s ^ 2)) ^ 2 - 1) s := by
  have h := ((hasDerivAt_airyEnergy (s ^ 2)).comp s (hasDerivAt_pow 2 s)).const_mul π |>.sub
    (hasDerivAt_id s)
  refine HasDerivAt.congr_deriv (f := PhiS) h ?_
  norm_num
  ring

private lemma e_alg {a0 p q cs sn e1 e2 : ℝ} (ha0 : a0 ≠ 0) (hp : p ≠ 0) (hq : q = p⁻¹)
    (hcsn : cs ^ 2 + sn ^ 2 = 1) :
    a0 ^ 2 * ((1 / a0 * p * sn + e1) ^ 2 + (p ^ 2) ^ 2 * (1 / a0 * q * cs + e2) ^ 2) - p ^ 2 =
      2 * a0 * p * sn * e1 + a0 ^ 2 * e1 ^ 2 + 2 * a0 * p ^ 3 * cs * e2 + a0 ^ 2 * p ^ 4 * e2 ^ 2 := by
  subst hq
  field_simp
  linear_combination p ^ 2 * hcsn

/-- `|π E(p⁴) - p²| ≤ 3 q⁴` from the first-order asymptotics (`q = p⁻¹`). -/
private lemma phi_first_order_p {p : ℝ} (hp : 1 ≤ p) :
    |π * airyEnergy ((p ^ 2) ^ 2) - p ^ 2| ≤ 3 / (p ^ 2) ^ 2 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hs0 : 0 < p ^ 2 := by positivity
  have h1 := airyAi'_neg_sq_first_p hs0
  have h2 := airyAi_neg_sq_first_p hs0
  rw [Real.sqrt_sq hp0.le] at h1 h2
  set q : ℝ := p⁻¹ with hq
  have hq0 : 0 < q := inv_pos.mpr hp0
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ hp
  have hqp : q * p = 1 := inv_mul_cancel₀ hp0.ne'
  have hpq : p * q = 1 := by rw [mul_comm]; exact hqp
  set θ : ℝ := 2 / 3 * (p ^ 2) ^ 3 - π / 4 with hθ
  set cs := Real.cos θ with hcs
  set sn := Real.sin θ with hsn
  set a' := airyAi' (-((p ^ 2) ^ 2)) with ha'
  set a := airyAi (-((p ^ 2) ^ 2)) with ha
  have hsp : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  set e1 := a' - 1 / √π * p * sn with he1
  set e2 := a - 1 / √π * q * cs with he2
  have he1b : |e1| ≤ 2 / 5 * q ^ 5 := by
    refine h1.trans (le_of_eq ?_)
    rw [hq, inv_pow]
  have he2b : |e2| ≤ 1 / 8 * q ^ 7 := by
    refine h2.trans (le_of_eq ?_)
    rw [hq, inv_pow]
  have hπ : π < 3.15 := Real.pi_lt_d2
  have hsq : √π < 9 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith only [hπ]
  have hcsn : cs ^ 2 + sn ^ 2 = 1 := by rw [hcs, hsn]; exact Real.cos_sq_add_sin_sq θ
  have eE : π * airyEnergy ((p ^ 2) ^ 2) - p ^ 2 =
      2 * √π * p * sn * e1 + √π ^ 2 * e1 ^ 2 + 2 * √π * p ^ 3 * cs * e2 + √π ^ 2 * p ^ 4 * e2 ^ 2 := by
    have ha' : a' = 1 / √π * p * sn + e1 := by rw [he1]; ring
    have ha2 : a = 1 / √π * q * cs + e2 := by rw [he2]; ring
    have := e_alg (a0 := √π) (p := p) (q := q) (cs := cs) (sn := sn) (e1 := e1) (e2 := e2) hsp
      hp0.ne' hq hcsn
    rw [← this, Real.sq_sqrt Real.pi_pos.le]
    unfold airyEnergy
    change π * (a' ^ 2 + (p ^ 2) ^ 2 * a ^ 2) - p ^ 2 = _
    rw [ha', ha2]
  have hq4 : q ^ 10 ≤ q ^ 4 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
  have hq14 : q ^ 14 ≤ q ^ 4 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
  have m1 : p * q ^ 5 = q ^ 4 := by
    calc p * q ^ 5 = (p * q) * q ^ 4 := by ring
      _ = q ^ 4 := by rw [hpq, one_mul]
  have m2 : p ^ 3 * q ^ 7 = q ^ 4 := by
    calc p ^ 3 * q ^ 7 = (p * q) ^ 3 * q ^ 4 := by ring
      _ = q ^ 4 := by rw [hpq]; ring
  have m3 : p ^ 4 * q ^ 14 = q ^ 10 := by
    calc p ^ 4 * q ^ 14 = (p * q) ^ 4 * q ^ 10 := by ring
      _ = q ^ 10 := by rw [hpq]; ring
  have hq4' : 0 ≤ q ^ 4 := by positivity
  have hsq0 : 0 ≤ √π := Real.sqrt_nonneg _
  have hp3 : 0 ≤ p ^ 3 := by positivity
  have hp4 : 0 ≤ p ^ 4 := by positivity
  have t1 : |2 * √π * p * sn * e1| ≤ 3 / 2 * q ^ 4 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hsq0, abs_of_pos hp0]
    have hs1 : |sn| ≤ 1 := Real.abs_sin_le_one _
    have : 2 * √π * p * |sn| * |e1| ≤ 2 * (9 / 5) * p * 1 * (2 / 5 * q ^ 5) := by
      apply mul_le_mul _ he1b (abs_nonneg _) (by positivity)
      apply mul_le_mul _ hs1 (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq.le (by norm_num)) hp0.le
    calc _ ≤ 2 * (9 / 5) * p * 1 * (2 / 5 * q ^ 5) := this
      _ = 36 / 25 * (p * q ^ 5) := by ring
      _ = 36 / 25 * q ^ 4 := by rw [m1]
      _ ≤ _ := by nlinarith only [hq4']
  have t2 : |√π ^ 2 * e1 ^ 2| ≤ 3 / 5 * q ^ 4 := by
    rw [Real.sq_sqrt Real.pi_pos.le, abs_mul, abs_of_pos Real.pi_pos, abs_pow]
    have : |e1| ^ 2 ≤ (2 / 5 * q ^ 5) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) he1b 2
    have e : (2 / 5 * q ^ 5) ^ 2 = 4 / 25 * q ^ 10 := by ring
    nlinarith only [this, e, hq4, hπ, Real.pi_pos, pow_nonneg hq0.le 10, hq4']
  have t3 : |2 * √π * p ^ 3 * cs * e2| ≤ 1 / 2 * q ^ 4 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hsq0, abs_of_nonneg hp3]
    have hc1 : |cs| ≤ 1 := Real.abs_cos_le_one _
    have : 2 * √π * p ^ 3 * |cs| * |e2| ≤ 2 * (9 / 5) * p ^ 3 * 1 * (1 / 8 * q ^ 7) := by
      apply mul_le_mul _ he2b (abs_nonneg _) (by positivity)
      apply mul_le_mul _ hc1 (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq.le (by norm_num)) hp3
    calc _ ≤ 2 * (9 / 5) * p ^ 3 * 1 * (1 / 8 * q ^ 7) := this
      _ = 9 / 20 * (p ^ 3 * q ^ 7) := by ring
      _ = 9 / 20 * q ^ 4 := by rw [m2]
      _ ≤ _ := by nlinarith only [hq4']
  have t4 : |√π ^ 2 * p ^ 4 * e2 ^ 2| ≤ 1 / 10 * q ^ 4 := by
    rw [Real.sq_sqrt Real.pi_pos.le, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hp4,
      abs_pow]
    have : |e2| ^ 2 ≤ (1 / 8 * q ^ 7) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) he2b 2
    have e : p ^ 4 * (1 / 8 * q ^ 7) ^ 2 = 1 / 64 * q ^ 10 := by
      calc p ^ 4 * (1 / 8 * q ^ 7) ^ 2 = 1 / 64 * (p ^ 4 * q ^ 14) := by ring
        _ = _ := by rw [m3]
    have h5 : p ^ 4 * |e2| ^ 2 ≤ 1 / 64 * q ^ 10 := by
      rw [← e]; exact mul_le_mul_of_nonneg_left this hp4
    have h6 : π * (p ^ 4 * |e2| ^ 2) ≤ π * (1 / 64 * q ^ 10) := mul_le_mul_of_nonneg_left h5 Real.pi_pos.le
    nlinarith only [h6, hq4, hπ, Real.pi_pos, pow_nonneg hq0.le 10, hq4']
  have a1 := abs_add_three (2 * √π * p * sn * e1) (√π ^ 2 * e1 ^ 2) (2 * √π * p ^ 3 * cs * e2)
  have a2 := abs_add_le (2 * √π * p * sn * e1 + √π ^ 2 * e1 ^ 2 + 2 * √π * p ^ 3 * cs * e2)
    (√π ^ 2 * p ^ 4 * e2 ^ 2)
  rw [eE]
  have e3 : 3 / (p ^ 2) ^ 2 = 3 * q ^ 4 := by rw [hq, inv_pow]; field_simp
  rw [e3]
  linarith only [a1, a2, t1, t2, t3, t4, hq4']

/-- A function with derivative `≤ 5 s⁻⁶` in absolute value, tending to `0`, is at most `a⁻⁵` at `a`. -/
private lemma abs_le_of_decay {g g' : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : ∀ s, a ≤ s → HasDerivAt g (g' s) s) (hb : ∀ s, a ≤ s → |g' s| ≤ 5 / s ^ 6)
    (hlim : Tendsto g atTop (𝓝 0)) : |g a| ≤ 1 / a ^ 5 := by
  let β : ℝ → ℝ := fun s => (s ^ 5)⁻¹
  have hβ : ∀ s : ℝ, s ≠ 0 → HasDerivAt β (-(5 / s ^ 6)) s := by
    intro s hs
    have h := (hasDerivAt_pow 5 s).inv (pow_ne_zero 5 hs)
    refine h.congr_deriv ?_
    field_simp
    norm_num
    ring
  have hβl : Tendsto β atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  have hpos : ∀ s, a ≤ s → 0 < s := fun s hs => lt_of_lt_of_le ha hs
  have hβa : β a = 1 / a ^ 5 := by simp [β]
  have hplus : AntitoneOn (fun s => g s + β s) (Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici a) ?_ ?_ ?_
    · exact fun s hs => ((hg s hs).add (hβ s (hpos s hs).ne')).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact ((hg s hs.le).add (hβ s (hpos s hs.le).ne')).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hd : HasDerivAt (fun s => g s + β s) (g' s + -(5 / s ^ 6)) s :=
        (hg s hs.le).add (hβ s (hpos s hs.le).ne')
      rw [hd.deriv]
      have := (abs_le.mp (hb s hs.le)).2
      linarith only [this]
  have hminus : MonotoneOn (fun s => g s - β s) (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) ?_ ?_ ?_
    · exact fun s hs => ((hg s hs).sub (hβ s (hpos s hs).ne')).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact ((hg s hs.le).sub (hβ s (hpos s hs.le).ne')).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hd : HasDerivAt (fun s => g s - β s) (g' s - -(5 / s ^ 6)) s :=
        (hg s hs.le).sub (hβ s (hpos s hs.le).ne')
      rw [hd.deriv]
      have := (abs_le.mp (hb s hs.le)).1
      linarith only [this]
  have hl1 : Tendsto (fun s => g s + β s) atTop (𝓝 0) := by simpa using hlim.add hβl
  have hl2 : Tendsto (fun s => g s - β s) atTop (𝓝 0) := by simpa using hlim.sub hβl
  have h1 : 0 ≤ g a + β a :=
    le_of_tendsto hl1
      ((eventually_ge_atTop a).mono fun S hS => hplus (mem_Ici.mpr le_rfl) (mem_Ici.mpr hS) hS)
  have h2 : g a - β a ≤ 0 :=
    ge_of_tendsto hl2
      ((eventually_ge_atTop a).mono fun S hS => hminus (mem_Ici.mpr le_rfl) (mem_Ici.mpr hS) hS)
  rw [abs_le]
  constructor <;> linarith only [h1, h2, hβa]

/-- `|cos θ| ≤ √π p |Ai(-p⁴)| + q⁶/2` for `θ = (2/3)p⁶ - π/4`, `q = p⁻¹`. -/
private lemma cos_bound_p {p : ℝ} (hp : 1 ≤ p) :
    |Real.cos (2 / 3 * (p ^ 2) ^ 3 - π / 4)| ≤
      √π * p * |airyAi (-((p ^ 2) ^ 2))| + 1 / 2 * (p⁻¹) ^ 6 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hs0 : 0 < p ^ 2 := by positivity
  have h := airyAi_neg_sq_asymptotic_p hs0
  rw [Real.sqrt_sq hp0.le] at h
  set q : ℝ := p⁻¹ with hq
  have hq0 : 0 < q := inv_pos.mpr hp0
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ hp
  have hqp : q * p = 1 := inv_mul_cancel₀ hp0.ne'
  have hε : (5 / 72) / (2 / 3 * (p ^ 2) ^ 3) = 5 / 48 * q ^ 6 := by
    rw [hq]; field_simp; ring
  rw [hε] at h
  set θ : ℝ := 2 / 3 * (p ^ 2) ^ 3 - π / 4 with hθ
  set cs := Real.cos θ with hcs
  set sn := Real.sin θ with hsn
  set y := airyAi (-((p ^ 2) ^ 2)) with hy
  set r : ℝ := y - 1 / √π * q * (cs + 5 / 48 * q ^ 6 * sn) with hr
  have hsp : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq0 : 0 ≤ √π := Real.sqrt_nonneg _
  have hπ : π < 3.15 := Real.pi_lt_d2
  have hsq : √π < 9 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith only [hπ]
  have hrb : |r| ≤ 1 / 5 * q ^ 13 := by
    refine h.trans (le_of_eq ?_)
    rw [hq, inv_pow]
  have hu : cs + 5 / 48 * q ^ 6 * sn = √π * p * (y - r) := by
    have : y - r = 1 / √π * q * (cs + 5 / 48 * q ^ 6 * sn) := by rw [hr]; ring
    rw [this]
    symm
    calc √π * p * (1 / √π * q * (cs + 5 / 48 * q ^ 6 * sn))
        = (√π * (1 / √π)) * (q * p) * (cs + 5 / 48 * q ^ 6 * sn) := by ring
      _ = _ := by rw [mul_one_div_cancel hsp, hqp]; ring
  have hq12 : q ^ 13 * p = q ^ 12 := by
    calc q ^ 13 * p = (q * p) * q ^ 12 := by ring
      _ = q ^ 12 := by rw [hqp, one_mul]
  have hq6 : q ^ 12 ≤ q ^ 6 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
  have hq6' : q ^ 6 ≤ 1 := pow_le_one₀ hq0.le hq1
  have hq6'' : 0 ≤ q ^ 6 := by positivity
  have hsn1 : |sn| ≤ 1 := Real.abs_sin_le_one _
  have h1 : |cs| ≤ |cs + 5 / 48 * q ^ 6 * sn| + 5 / 48 * q ^ 6 := by
    have := abs_sub (cs + 5 / 48 * q ^ 6 * sn) (5 / 48 * q ^ 6 * sn)
    rw [add_sub_cancel_right] at this
    have h2 : |5 / 48 * q ^ 6 * sn| ≤ 5 / 48 * q ^ 6 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 5 / 48 * q ^ 6)]
      nlinarith only [hsn1, hq6'']
    linarith only [this, h2]
  have h3 : |cs + 5 / 48 * q ^ 6 * sn| ≤ √π * p * |y| + √π / 5 * q ^ 6 := by
    rw [hu, abs_mul, abs_mul, abs_of_nonneg hsq0, abs_of_pos hp0]
    have := abs_sub y r
    have h4 : |y - r| ≤ |y| + |r| := this
    have h5 : √π * p * |r| ≤ √π / 5 * q ^ 6 := by
      calc √π * p * |r| ≤ √π * p * (1 / 5 * q ^ 13) :=
            mul_le_mul_of_nonneg_left hrb (by positivity)
        _ = √π / 5 * (q ^ 13 * p) := by ring
        _ = √π / 5 * q ^ 12 := by rw [hq12]
        _ ≤ √π / 5 * q ^ 6 := mul_le_mul_of_nonneg_left hq6 (by positivity)
    nlinarith only [h4, h5, mul_nonneg hsq0 hp0.le, abs_nonneg y, abs_nonneg r]
  have hq6c : √π / 5 * q ^ 6 + 5 / 48 * q ^ 6 ≤ 1 / 2 * q ^ 6 := by
    nlinarith only [hsq, hq6'']
  linarith only [h1, h3, hq6c]

private lemma energy_p {p : ℝ} (hp : 1 ≤ p) :
    |π * airyEnergy ((p ^ 2) ^ 2) - p ^ 2| ≤
      (p⁻¹) ^ 3 * |airyAi (-((p ^ 2) ^ 2))| + 2 * (p⁻¹) ^ 10 := by
  have hp0 : 0 < p := by linarith only [hp]
  set q : ℝ := p⁻¹ with hq
  have hq0 : 0 < q := inv_pos.mpr hp0
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ hp
  have hqp : q * p = 1 := inv_mul_cancel₀ hp0.ne'
  have ha1 : 1 ≤ p ^ 2 := one_le_pow₀ hp
  set a : ℝ := p ^ 2 with ha
  have ha0 : 0 < a := by linarith only [ha1]
  -- the comparison
  let g : ℝ → ℝ := fun s => PhiS s - PsiS s
  let g' : ℝ → ℝ := fun s => 2 * s * π * airyAi (-(s ^ 2)) ^ 2 - 1 -
    (Real.sin (4 / 3 * s ^ 3) - 5 / 24 * Real.cos (4 / 3 * s ^ 3) / s ^ 3 +
      85 / 96 * Real.sin (4 / 3 * s ^ 3) / s ^ 6)
  have hg : ∀ s, a ≤ s → HasDerivAt g (g' s) s := fun s hs =>
    (hasDerivAt_PhiS s).sub (hasDerivAt_PsiS (by linarith only [hs, ha0] : s ≠ 0)) |>.congr_deriv
      (by simp only [g'])
  have hb : ∀ s, a ≤ s → |g' s| ≤ 5 / s ^ 6 := fun s hs =>
    phi_deriv_approx_s (by linarith only [hs, ha1])
  have hPhi : ∀ s, 1 ≤ s → |PhiS s| ≤ 3 / s ^ 2 := by
    intro s hs
    have h := phi_first_order_p (Real.one_le_sqrt.mpr hs)
    rw [Real.sq_sqrt (by linarith only [hs])] at h
    exact h
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => 4 / s ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    rw [Real.norm_eq_abs]
    have h1 := hPhi s hs
    have h2 := abs_PsiS_le hs
    have h3 := abs_sub (PhiS s) (PsiS s)
    have : 3 / s ^ 2 + 1 / s ^ 2 = 4 / s ^ 2 := by ring
    simp only [g]
    linarith only [h1, h2, h3, this]
  have hgb : |g a| ≤ 1 / a ^ 5 := abs_le_of_decay ha0 hg hb hlim
  -- bound the model
  have hcos := cos_bound_p hp
  set θ : ℝ := 2 / 3 * (p ^ 2) ^ 3 - π / 4 with hθ
  have hph : 4 / 3 * a ^ 3 = 2 * θ + π / 2 := by rw [hθ, ha]; ring
  have hc2 : |Real.cos (4 / 3 * a ^ 3)| ≤ 2 * |Real.cos θ| := by
    rw [hph, Real.cos_add_pi_div_two, abs_neg, Real.sin_two_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have := Real.abs_sin_le_one θ
    nlinarith only [this, abs_nonneg (Real.cos θ)]
  have hPsi : |PsiS a| ≤ |Real.cos (4 / 3 * a ^ 3)| / (4 * a ^ 2) + 17 / 96 / a ^ 5 := by
    unfold PsiS
    have := abs_sub (-Real.cos (4 / 3 * a ^ 3) / (4 * a ^ 2)) (17 / 96 * Real.sin (4 / 3 * a ^ 3) / a ^ 5)
    have t1 : |-Real.cos (4 / 3 * a ^ 3) / (4 * a ^ 2)| = |Real.cos (4 / 3 * a ^ 3)| / (4 * a ^ 2) := by
      rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 * a ^ 2)]
    have t2 : |17 / 96 * Real.sin (4 / 3 * a ^ 3) / a ^ 5| ≤ 17 / 96 / a ^ 5 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < a ^ 5),
        abs_of_pos (by norm_num : (0 : ℝ) < 17 / 96)]
      have := Real.abs_sin_le_one (4 / 3 * a ^ 3)
      calc 17 / 96 * |Real.sin (4 / 3 * a ^ 3)| / a ^ 5 ≤ 17 / 96 * 1 / a ^ 5 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) (by positivity)
        _ = _ := by ring
    linarith only [this, t1, t2]
  -- convert to powers of q
  have e5 : 1 / a ^ 5 = q ^ 10 := by rw [ha, hq, inv_pow]; field_simp
  have e4 : 1 / (4 * a ^ 2) = 1 / 4 * q ^ 4 := by rw [ha, hq, inv_pow]; field_simp
  have hq10 : q ^ 10 ≤ 1 := pow_le_one₀ hq0.le hq1
  have hq4p : q ^ 4 * p = q ^ 3 := by
    calc q ^ 4 * p = (q * p) * q ^ 3 := by ring
      _ = q ^ 3 := by rw [hqp, one_mul]
  have hq10' : q ^ 4 * q ^ 6 = q ^ 10 := by ring
  have hπ : π < 3.15 := Real.pi_lt_d2
  have hsq : √π < 9 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith only [hπ]
  have hcsb : |Real.cos (4 / 3 * a ^ 3)| / (4 * a ^ 2) ≤
      (1 / 2) * q ^ 4 * (√π * p * |airyAi (-((p ^ 2) ^ 2))| + 1 / 2 * q ^ 6) := by
    rw [div_eq_mul_one_div, e4]
    have hq4 : 0 ≤ q ^ 4 := by positivity
    calc |Real.cos (4 / 3 * a ^ 3)| * (1 / 4 * q ^ 4) ≤ (2 * |Real.cos θ|) * (1 / 4 * q ^ 4) :=
          mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ = (1 / 2) * q ^ 4 * |Real.cos θ| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcos (by positivity)
  have hexp : (1 / 2) * q ^ 4 * (√π * p * |airyAi (-((p ^ 2) ^ 2))| + 1 / 2 * q ^ 6) =
      (√π / 2) * (q ^ 4 * p) * |airyAi (-((p ^ 2) ^ 2))| + 1 / 4 * (q ^ 4 * q ^ 6) := by ring
  rw [hexp, hq4p, hq10'] at hcsb
  have hy0 : 0 ≤ q ^ 3 * |airyAi (-((p ^ 2) ^ 2))| := by positivity
  have hPhiS : |PhiS a| ≤ |PsiS a| + 1 / a ^ 5 := by
    have h2 := abs_add_le (PhiS a - PsiS a) (PsiS a)
    simp only [g] at hgb
    rw [sub_add_cancel] at h2
    linarith only [h2, hgb]
  change |PhiS a| ≤ q ^ 3 * |airyAi (-((p ^ 2) ^ 2))| + 2 * q ^ 10
  have hsy : √π / 2 * q ^ 3 * |airyAi (-((p ^ 2) ^ 2))| ≤ q ^ 3 * |airyAi (-((p ^ 2) ^ 2))| := by
    nlinarith only [hsq, hy0]
  have e6 : 17 / 96 / a ^ 5 = 17 / 96 * q ^ 10 := by rw [div_eq_mul_one_div, e5]
  linarith only [hPhiS, hPsi, hcsb, hsy, e5, e6, pow_nonneg hq0.le 10]

/-- **The Airy energy on the negative axis** (derived from DLMF 9.7.9-9.7.10, with the `u₁` correction, by integrating
the exact identity `E' = Ai(-t)²`): for `v ≥ 1`,
`|π (Ai'(-v)² + v Ai(-v)²) - √v| ≤ 2 (v^{-3/4} |Ai(-v)| + v^{-5/2})`.  The oscillatory leading part is
`-cos((4/3)v^{3/2})/(4v)`, which vanishes at the zeros of `Ai(-v)`. -/
theorem airy_energy_asymptotic : ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v →
    |π * (airyAi' (-v) ^ 2 + v * airyAi (-v) ^ 2) - √v| ≤
      C * (v ^ (-(3 / 4) : ℝ) * |airyAi (-v)| + v ^ (-(5 / 2) : ℝ)) := by
  refine ⟨2, by norm_num, fun v hv => ?_⟩
  have hv0 : 0 < v := by linarith only [hv]
  set p : ℝ := √(√v) with hp
  have hp1 : 1 ≤ p := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hv)
  have hp0 : 0 < p := by linarith only [hp1]
  have hpv : (p ^ 2) ^ 2 = v := by
    rw [hp, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hv0.le]
  have hpsq : p ^ 2 = √v := by rw [hp, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have h := energy_p hp1
  rw [hpv, hpsq] at h
  have e1 : v ^ (-(3 / 4) : ℝ) = (p⁻¹) ^ 3 := by
    rw [← hpv, sq_sq_rpow (by positivity : 0 < p ^ 2), sq_sq_rpow hp0,
      show 2 * (2 * -(3 / 4 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp0.le,
      Real.rpow_natCast, inv_pow]
  have e2 : v ^ (-(5 / 2) : ℝ) = (p⁻¹) ^ 10 := by
    rw [← hpv, sq_sq_rpow (by positivity : 0 < p ^ 2), sq_sq_rpow hp0,
      show 2 * (2 * -(5 / 2 : ℝ)) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp0.le,
      Real.rpow_natCast, inv_pow]
  rw [e1, e2]
  have e3 : airyEnergy v = airyAi' (-v) ^ 2 + v * airyAi (-v) ^ 2 := rfl
  rw [← e3]
  have hy0 : 0 ≤ p⁻¹ ^ 3 * |airyAi (-v)| := mul_nonneg (pow_nonneg (inv_nonneg.mpr hp0.le) 3) (abs_nonneg _)
  linarith only [h, hy0]

/-- info: 'FormalResearch.Special.airy_energy_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_energy_asymptotic

end FormalResearch.Special
