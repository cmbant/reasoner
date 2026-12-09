module

public import Mathlib

/-!
# Paper J, Phase III P5b: the arithmetic of the order-1 row Casoratian (`lem:smo-bulkphase` (2))

Source: Paper J `app_thmA.tex`, `lem:smo-bulkphase` (2): "`C_n = a_n rho_L rho_R [sin theta sin(S_0/h - pi/2) + O(h)]`".

Pure real arithmetic.  Two adjacent rows `n, n+1` of an overlap carry a left solution `p` and a right solution `q` with
`p_r = rho_r (cos a_r + O(h))`, `q_r = sigma_r (cos(Phi - a_r) + O(h))` (`a_r + b_r = Phi`, `thetaL_add_mirror`), the amplitudes changing by a relative `O(h)` between the two rows
(`ampRow_step`).  Then the row Casoratian is `rho sigma' [sin Phi sin theta + O(h)]` with `theta = a_{n+1} - a_n`.

## Proved here (axiom-pinned)

* `cos_cas_identity`: `cos a cos(Phi - b) - cos b cos(Phi - a) = sin Phi sin(b - a)`.
* `sin_ge_sin_of_mem`: `sin theta_1 <= sin theta` for `theta_1 <= theta <= pi - theta_1`, `0 < theta_1 <= pi/2`.
* `cas_pair`: the row Casoratian estimate with the explicit constant `casK E Cr`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

/-- `cos a cos(Phi - b) - cos b cos(Phi - a) = sin Phi sin(b - a)`. -/
lemma cos_cas_identity (a b Φ : ℝ) :
    Real.cos a * Real.cos (Φ - b) - Real.cos b * Real.cos (Φ - a) = Real.sin Φ * Real.sin (b - a) := by
  rw [Real.cos_sub, Real.cos_sub, Real.sin_sub]
  ring

/-- `sin theta_1 <= sin theta` for `theta in [theta_1, pi - theta_1]`, `theta_1 in (0, pi/2]`. -/
lemma sin_ge_sin_of_mem {θ θ1 : ℝ} (h1 : 0 < θ1) (h2 : θ1 ≤ Real.pi / 2) (hθ1 : θ1 ≤ θ) (hθ2 : θ ≤ Real.pi - θ1) :
    Real.sin θ1 ≤ Real.sin θ := by
  have hpi := Real.pi_pos
  rcases le_total θ (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hθ1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- The explicit constant of `cas_pair`. -/
def casK (E Cr : ℝ) : ℝ := 4 * E + 2 * E ^ 2 + Cr * (2 + Cr) * (1 + E) ^ 2

lemma casK_nonneg {E Cr : ℝ} (hE : 0 ≤ E) (hC : 0 ≤ Cr) : 0 ≤ casK E Cr := by
  unfold casK; positivity

/-- `|x - y - z| <= |x| + |y| + |z|`. -/
lemma abs_sub3' (x y z : ℝ) : |x - y - z| ≤ |x| + |y| + |z| := by
  rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases y with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases z with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rcases abs_cases (x - y - z) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> linarith

/-- The expansion of the product of two perturbed row values. -/
lemma cas_row_arith {ca cb ca' cb' e f e' f' E h r Cε : ℝ} (hca : |ca| ≤ 1) (hcb : |cb| ≤ 1) (hca' : |ca'| ≤ 1) (hcb' : |cb'| ≤ 1)
    (he : |e| ≤ E * h) (hf : |f| ≤ E * h) (he' : |e'| ≤ E * h) (hf' : |f'| ≤ E * h) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hE : 0 ≤ E)
    (hCε : 0 ≤ Cε) (hr : |r - 1| ≤ Cε * h) :
    |(ca + e) * (cb' + f') - r * ((ca' + e') * (cb + f)) - (ca * cb' - ca' * cb)| ≤ (4 * E + 2 * E ^ 2 + Cε * (1 + E) ^ 2) * h := by
  have hEh : 0 ≤ E * h := mul_nonneg hE hh0
  have hEh1 : E * h ≤ E := by nlinarith only [hE, hh1]
  have hq : |(ca' + e') * (cb + f)| ≤ (1 + E) ^ 2 := by
    rw [abs_mul]
    have h1 : |ca' + e'| ≤ 1 + E := (abs_add_le _ _).trans (add_le_add hca' (he'.trans hEh1))
    have h2 : |cb + f| ≤ 1 + E := (abs_add_le _ _).trans (add_le_add hcb (hf.trans hEh1))
    calc |ca' + e'| * |cb + f| ≤ (1 + E) * (1 + E) := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
      _ = (1 + E) ^ 2 := by ring
  have e1 : (ca + e) * (cb' + f') - r * ((ca' + e') * (cb + f)) - (ca * cb' - ca' * cb)
      = (ca * f' + e * cb' + e * f') - (ca' * f + e' * cb + e' * f) - (r - 1) * ((ca' + e') * (cb + f)) := by ring
  rw [e1]
  have t1 : |ca * f'| ≤ E * h := by
    rw [abs_mul]; calc |ca| * |f'| ≤ 1 * (E * h) := mul_le_mul hca hf' (abs_nonneg _) zero_le_one
      _ = E * h := one_mul _
  have t2 : |e * cb'| ≤ E * h := by
    rw [abs_mul]; calc |e| * |cb'| ≤ (E * h) * 1 := mul_le_mul he hcb' (abs_nonneg _) hEh
      _ = E * h := mul_one _
  have t3 : |e * f'| ≤ E ^ 2 * h := by
    rw [abs_mul]
    calc |e| * |f'| ≤ (E * h) * (E * h) := mul_le_mul he hf' (abs_nonneg _) hEh
      _ = E ^ 2 * (h * h) := by ring
      _ ≤ E ^ 2 * h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh0 hh1) (sq_nonneg E)
  have t4 : |ca' * f| ≤ E * h := by
    rw [abs_mul]; calc |ca'| * |f| ≤ 1 * (E * h) := mul_le_mul hca' hf (abs_nonneg _) zero_le_one
      _ = E * h := one_mul _
  have t5 : |e' * cb| ≤ E * h := by
    rw [abs_mul]; calc |e'| * |cb| ≤ (E * h) * 1 := mul_le_mul he' hcb (abs_nonneg _) hEh
      _ = E * h := mul_one _
  have t6 : |e' * f| ≤ E ^ 2 * h := by
    rw [abs_mul]
    calc |e'| * |f| ≤ (E * h) * (E * h) := mul_le_mul he' hf (abs_nonneg _) hEh
      _ = E ^ 2 * (h * h) := by ring
      _ ≤ E ^ 2 * h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh0 hh1) (sq_nonneg E)
  have t7 : |(r - 1) * ((ca' + e') * (cb + f))| ≤ Cε * h * (1 + E) ^ 2 := by
    rw [abs_mul]; exact mul_le_mul hr hq (abs_nonneg _) (mul_nonneg hCε hh0)
  have hX1 : |ca * f' + e * cb' + e * f'| ≤ (2 * E + E ^ 2) * h := by
    calc |ca * f' + e * cb' + e * f'| ≤ |ca * f' + e * cb'| + |e * f'| := abs_add_le _ _
      _ ≤ (E * h + E * h) + E ^ 2 * h := add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3
      _ = (2 * E + E ^ 2) * h := by ring
  have hX2 : |ca' * f + e' * cb + e' * f| ≤ (2 * E + E ^ 2) * h := by
    calc |ca' * f + e' * cb + e' * f| ≤ |ca' * f + e' * cb| + |e' * f| := abs_add_le _ _
      _ ≤ (E * h + E * h) + E ^ 2 * h := add_le_add ((abs_add_le _ _).trans (add_le_add t4 t5)) t6
      _ = (2 * E + E ^ 2) * h := by ring
  have := abs_sub3' (ca * f' + e * cb' + e * f') (ca' * f + e' * cb + e' * f) ((r - 1) * ((ca' + e') * (cb + f)))
  calc _ ≤ _ := this
    _ ≤ (2 * E + E ^ 2) * h + (2 * E + E ^ 2) * h + Cε * h * (1 + E) ^ 2 := add_le_add (add_le_add hX1 hX2) t7
    _ = _ := by ring

/-- **The row Casoratian of two adjacent overlap rows** (`lem:smo-bulkphase` (2)): `p_n q_{n+1} - p_{n+1} q_n = rho sigma' [sin Phi sin theta + O(h)]` when
`p_r = rho_r (cos a_r + O(h))`, `q_r = sigma_r (cos(Phi - a_r) + O(h))`, `a_{n+1} = a_n + theta`, and the amplitudes change by a relative `O(h)`. -/
lemma cas_pair {ρ ρ' σ σ' pn pn' qn qn' a θ Φ h E Cr : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (hσ : 0 < σ) (hσ' : 0 < σ')
    (hp : |pn - ρ * Real.cos a| ≤ E * h * ρ) (hp' : |pn' - ρ' * Real.cos (a + θ)| ≤ E * h * ρ')
    (hq : |qn - σ * Real.cos (Φ - a)| ≤ E * h * σ) (hq' : |qn' - σ' * Real.cos (Φ - (a + θ))| ≤ E * h * σ')
    (hρr : |ρ' - ρ| ≤ Cr * h * ρ) (hσr : |σ - σ'| ≤ Cr * h * σ') (hh0 : 0 < h) (hh1 : h ≤ 1) (hE : 0 ≤ E) (hCr : 0 ≤ Cr) :
    |(pn * qn' - pn' * qn) - ρ * σ' * (Real.sin Φ * Real.sin θ)| ≤ casK E Cr * h * (ρ * σ') := by
  obtain ⟨e, he⟩ : ∃ e, e = (pn - ρ * Real.cos a) / ρ := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e', e' = (pn' - ρ' * Real.cos (a + θ)) / ρ' := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = (qn - σ * Real.cos (Φ - a)) / σ := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f', f' = (qn' - σ' * Real.cos (Φ - (a + θ))) / σ' := ⟨_, rfl⟩
  have bd : ∀ (x y ρ0 : ℝ), 0 < ρ0 → |x - ρ0 * y| ≤ E * h * ρ0 → |(x - ρ0 * y) / ρ0| ≤ E * h := by
    intro x y ρ0 h0 hx
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]; exact hx
  have hbe := bd _ _ _ hρ hp
  have hbe' := bd _ _ _ hρ' hp'
  have hbf := bd _ _ _ hσ hq
  have hbf' := bd _ _ _ hσ' hq'
  rw [← he] at hbe
  rw [← he'] at hbe'
  rw [← hf] at hbf
  rw [← hf'] at hbf'
  have epn : pn = ρ * (Real.cos a + e) := by rw [he]; field_simp; ring
  have epn' : pn' = ρ' * (Real.cos (a + θ) + e') := by rw [he']; field_simp; ring
  have eqn : qn = σ * (Real.cos (Φ - a) + f) := by rw [hf]; field_simp; ring
  have eqn' : qn' = σ' * (Real.cos (Φ - (a + θ)) + f') := by rw [hf']; field_simp; ring
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = ρ' / ρ := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = σ / σ' := ⟨_, rfl⟩
  have hρ'e : ρ' = ρ * r1 := by rw [hr1]; field_simp
  have hσe : σ = σ' * r2 := by rw [hr2]; field_simp
  have h1 : |r1 - 1| ≤ Cr * h := by
    have : r1 - 1 = (ρ' - ρ) / ρ := by rw [hr1]; field_simp
    rw [this, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]; exact hρr
  have h2 : |r2 - 1| ≤ Cr * h := by
    have : r2 - 1 = (σ - σ') / σ' := by rw [hr2]; field_simp
    rw [this, abs_div, abs_of_pos hσ', div_le_iff₀ hσ']; exact hσr
  have hr2b : |r2| ≤ 1 + Cr := by
    have : |r2| ≤ |r2 - 1| + 1 := by
      have := abs_add_le (r2 - 1) 1
      simpa using this
    have h3 : Cr * h ≤ Cr := mul_le_of_le_one_right hCr hh1
    linarith
  have hr : |r1 * r2 - 1| ≤ (Cr * (2 + Cr)) * h := by
    have e : r1 * r2 - 1 = (r1 - 1) * r2 + (r2 - 1) := by ring
    rw [e]
    calc |(r1 - 1) * r2 + (r2 - 1)| ≤ |(r1 - 1) * r2| + |r2 - 1| := abs_add_le _ _
      _ ≤ (Cr * h) * (1 + Cr) + Cr * h := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul h1 hr2b (abs_nonneg _) (by positivity)) h2
      _ = (Cr * (2 + Cr)) * h := by ring
  have key := cas_row_arith (ca := Real.cos a) (cb := Real.cos (Φ - a)) (ca' := Real.cos (a + θ)) (cb' := Real.cos (Φ - (a + θ)))
    (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    hbe hbf hbe' hbf' hh0.le hh1 hE (mul_nonneg hCr (by linarith)) hr
  have hmain : Real.cos a * Real.cos (Φ - (a + θ)) - Real.cos (a + θ) * Real.cos (Φ - a) = Real.sin Φ * Real.sin θ := by
    have := cos_cas_identity a (a + θ) Φ
    rw [this]; congr 2; ring
  rw [hmain] at key
  have eq : (pn * qn' - pn' * qn) - ρ * σ' * (Real.sin Φ * Real.sin θ)
      = ρ * σ' * ((Real.cos a + e) * (Real.cos (Φ - (a + θ)) + f') - r1 * r2 * ((Real.cos (a + θ) + e') * (Real.cos (Φ - a) + f))
          - (Real.sin Φ * Real.sin θ)) := by
    rw [epn, epn', eqn, eqn', hρ'e, hσe]; ring
  rw [eq, abs_mul, abs_of_pos (mul_pos hρ hσ')]
  have hK : (4 * E + 2 * E ^ 2 + Cr * (2 + Cr) * (1 + E) ^ 2) * h = casK E Cr * h := by unfold casK; ring
  calc ρ * σ' * |_| ≤ ρ * σ' * ((4 * E + 2 * E ^ 2 + Cr * (2 + Cr) * (1 + E) ^ 2) * h) :=
        mul_le_mul_of_nonneg_left key (mul_pos hρ hσ').le
    _ = casK E Cr * h * (ρ * σ') := by rw [hK]; ring

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.cas_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.cas_pair

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.sin_ge_sin_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.sin_ge_sin_of_mem

end FormalResearch.JacobiEigenvectors.TheoremA

end
