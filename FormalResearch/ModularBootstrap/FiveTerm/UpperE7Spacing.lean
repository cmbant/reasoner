module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7GammaSites
public import FormalResearch.ModularBootstrap.Upper.Ramped.RampedDesignPhase

/-!
# FIVE-U package E7, part 28: the spacing of the sites in the `x` chart (E7.7h)

`chiTilde_deriv_two_sided`: `λ a^{2/3} ≤ L (a χ̃'(a))` and `a χ̃'(a) ≤ U λ a^{2/3}` for `1 ≤ a ≤ 2N_split`
(`tilde_derivs`, `S_sizes`).  `chiTilde_gap`: `λ (b - a) ≤ L b^{1/3} (χ̃(b) - χ̃(a))` for `1 ≤ a ≤ b ≤ 2N`.
`tail_rpow`: `∑_{m < k ≤ N} k^{-4/3} ≤ 3 m^{-1/3}`.  Class: proved.
-/

@[expose] public section

open Set Finset

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.FiveTerm.UpperE6

theorem chiTilde_deriv_two_sided (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ L U c1 : ℝ, 0 < L ∧ 0 < U ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) →
      lam c * a ^ (2 / 3 : ℝ) ≤ L * (a * deriv (chiTilde P c) a) ∧
      a * deriv (chiTilde P c) a ≤ U * (lam c * a ^ (2 / 3 : ℝ)) := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivs P hν
  obtain ⟨L, Cc, hL, hCc, c1S, hc1S, hS⟩ := S_sizes P hB hKw
  have hν0 := P.ν0_pos
  have hk := kTip_pos
  refine ⟨L * B, 2 * Cc, max (max c1t c1S) (2 / P.ν0), by positivity, by positivity, le_trans hc1t
    ((le_max_left _ _).trans (le_max_left _ _)), fun c hc a ha ha2 => ?_⟩
  have hct : c1t ≤ c := (le_max_left _ _).trans (le_max_left _ _) |>.trans hc
  have hcS : c1S ≤ c := (le_max_right _ _).trans (le_max_left _ _) |>.trans hc
  have hcN : 2 / P.ν0 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1t]
  obtain ⟨t1, t2, t3, -, hT, hchi⟩ := htd c hct
  obtain ⟨hcl, hcu, -, hd1, -, -⟩ := hchi a ha ha2
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hac : a ≤ kTip / 4 * c := by nlinarith only [ha2, hNle, hν, hc0, hk]
  obtain ⟨hs1, hs2, hs3, -, -⟩ := hS c hcS t1 t2 t3 hT a ha hac
  obtain ⟨ht1l, ht1u, -⟩ := hT _ hcl hcu
  have hinv0 : 0 < (t1 (chiTilde P c a))⁻¹ := inv_pos.2 (by linarith)
  have hinvu : (t1 (chiTilde P c a))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinvl : B⁻¹ ≤ (t1 (chiTilde P c a))⁻¹ :=
    inv_anti₀ (by linarith) ((le_abs_self _).trans ht1u)
  have ha0 : 0 < a := by linarith
  have e : a * deriv (chiTilde P c) a = (t1 (chiTilde P c a))⁻¹ * (a * sj1 P c t1 a) := by
    rw [hd1]; ring
  have hq : 0 < a * sj1 P c t1 a := mul_pos ha0 hs1
  have hε : epsA c a = lam c * a ^ (2 / 3 : ℝ) := rfl
  constructor
  · rw [← hε, e]
    have h1 : B⁻¹ * (a * sj1 P c t1 a) ≤ (t1 (chiTilde P c a))⁻¹ * (a * sj1 P c t1 a) :=
      mul_le_mul_of_nonneg_right hinvl hq.le
    have h2 : epsA c a ≤ L * B * (B⁻¹ * (a * sj1 P c t1 a)) := by
      have : L * B * (B⁻¹ * (a * sj1 P c t1 a)) = L * (a * sj1 P c t1 a) := by field_simp
      rw [this]; exact hs2
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  · rw [← hε, e]
    calc (t1 (chiTilde P c a))⁻¹ * (a * sj1 P c t1 a) ≤ 2 * (Cc * epsA c a) :=
          mul_le_mul hinvu hs3 hq.le (by norm_num)
      _ = _ := by ring

theorem chiTilde_gap (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ L c1 : ℝ, 0 < L ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 * (Nsplit P c : ℝ) →
      lam c * (b - a) ≤ L * b ^ (1 / 3 : ℝ) * (chiTilde P c b - chiTilde P c a) := by
  obtain ⟨L, U, c1d, hL, hU, hc1d, hd⟩ := chiTilde_deriv_two_sided P hν
  obtain ⟨C0, c1s, hc1s, hs⟩ := chiTilde_scaleHyp P hν
  refine ⟨L, max c1d c1s, hL, hc1d.trans (le_max_left _ _), fun c hc a b ha hab hb => ?_⟩
  have hcd : c1d ≤ c := (le_max_left _ _).trans hc
  have hsc := hs c ((le_max_right _ _).trans hc)
  have hb0 : 0 < b := by linarith
  have hb3 : 0 < b ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hb0 _
  have hmono : ∀ t ∈ Icc a b, lam c / (L * b ^ (1 / 3 : ℝ)) ≤ deriv (chiTilde P c) t := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    obtain ⟨h1, -⟩ := hd c hcd t ht1 (by linarith [ht.2])
    have hr : t ^ (2 / 3 : ℝ) = t * t ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_one_add' ht0.le (by norm_num)]; norm_num
    have hr2 : b ^ (1 / 3 : ℝ) * t ^ (-(1 / 3) : ℝ) ≥ 1 := by
      have : t ^ (-(1 / 3) : ℝ) = (t ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg ht0.le _
      rw [this, ← div_eq_mul_inv, ge_iff_le, one_le_div (Real.rpow_pos_of_pos ht0 _)]
      exact Real.rpow_le_rpow ht0.le ht.2 (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    have hl := lam_pos7 (by linarith : 0 < c)
    have hder0 : 0 ≤ deriv (chiTilde P c) t := (hsc.pos t ht1).le
    have h1' : lam c * (t * t ^ (-(1 / 3) : ℝ)) ≤ L * (t * deriv (chiTilde P c) t) := hr ▸ h1
    have h2 : lam c * t ^ (-(1 / 3) : ℝ) ≤ L * deriv (chiTilde P c) t := by
      have : t * (lam c * t ^ (-(1 / 3) : ℝ)) ≤ t * (L * deriv (chiTilde P c) t) := by nlinarith only [h1']
      exact le_of_mul_le_mul_left this ht0
    have hs0 : 0 ≤ lam c * t ^ (-(1 / 3) : ℝ) := by positivity
    have h3 : lam c ≤ b ^ (1 / 3 : ℝ) * (lam c * t ^ (-(1 / 3) : ℝ)) := by
      nlinarith only [hr2, hl]
    calc lam c ≤ b ^ (1 / 3 : ℝ) * (lam c * t ^ (-(1 / 3) : ℝ)) := h3
      _ ≤ b ^ (1 / 3 : ℝ) * (L * deriv (chiTilde P c) t) := mul_le_mul_of_nonneg_left h2 hb3.le
      _ = _ := by ring
  have hdiff := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (f := chiTilde P c)
    (fun t ht => (hsc.d0 t (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => (hsc.d0 t (by linarith [(interior_subset ht : t ∈ Icc a b).1])).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hsc.d0 t (by linarith [(interior_subset ht : t ∈ Icc a b).1])).deriv]
      exact hmono t (interior_subset ht)) a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  have hq : lam c / (L * b ^ (1 / 3 : ℝ)) * (b - a) ≤ chiTilde P c b - chiTilde P c a := hdiff
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hq
  linarith only [hq]

theorem tail_rpow43 (M T : ℕ) :
    ∑ m ∈ Finset.Icc (M + 1) T, (m : ℝ) ^ (-(4 / 3) : ℝ) ≤ 4 * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) := by
  have hM0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have h1 : ((M : ℝ) + 1) ^ (-(4 / 3) : ℝ) ≤ ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (by norm_num)
  have h2 : (0 : ℝ) ≤ ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hM0.le _
  rcases le_or_gt (M + 1) T with hT | hT
  · have e : Finset.Icc (M + 1) T = insert (M + 1) (Finset.Ioc (M + 1) T) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [e, Finset.sum_insert (by simp)]
    have := sum_Ioc_rpow_neg_gt_one (p := 4 / 3) (by norm_num) (a := M + 1) (by omega) T
    push_cast at this ⊢
    have e1 : (1 : ℝ) - 4 / 3 = -(1 / 3) := by norm_num
    rw [e1] at this
    have e2 : ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) / (4 / 3 - 1) = 3 * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) := by ring
    rw [e2] at this
    linarith only [this, h1]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; linarith only [h2]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chiTilde_deriv_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiTilde_deriv_two_sided

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chiTilde_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiTilde_gap

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tail_rpow43' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_rpow43

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem chiTilde_deriv_two_sidedOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ L U c1 : ℝ, 0 < L ∧ 0 < U ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) →
      lam c * a ^ (2 / 3 : ℝ) ≤ L * (a * deriv (chiTildeOf D P c) a) ∧
      a * deriv (chiTildeOf D P c) a ≤ U * (lam c * a ^ (2 / 3 : ℝ)) := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivsOf D P hν
  obtain ⟨L, Cc, hL, hCc, c1S, hc1S, hS⟩ := S_sizesOf D P hB hKw
  have hν0 := P.ν0_pos
  have hk := kTip_pos
  refine ⟨L * B, 2 * Cc, max (max c1t c1S) (2 / P.ν0), by positivity, by positivity, le_trans hc1t
    ((le_max_left _ _).trans (le_max_left _ _)), fun c hc a ha ha2 => ?_⟩
  have hct : c1t ≤ c := (le_max_left _ _).trans (le_max_left _ _) |>.trans hc
  have hcS : c1S ≤ c := (le_max_right _ _).trans (le_max_left _ _) |>.trans hc
  have hcN : 2 / P.ν0 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1t]
  obtain ⟨t1, t2, t3, -, hT, hchi⟩ := htd c hct
  obtain ⟨hcl, hcu, -, hd1, -, -⟩ := hchi a ha ha2
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hac : a ≤ kTip / 4 * c := by nlinarith only [ha2, hNle, hν, hc0, hk]
  obtain ⟨hs1, hs2, hs3, -, -⟩ := hS c hcS t1 t2 t3 hT a ha hac
  obtain ⟨ht1l, ht1u, -⟩ := hT _ hcl hcu
  have hinv0 : 0 < (t1 (chiTildeOf D P c a))⁻¹ := inv_pos.2 (by linarith)
  have hinvu : (t1 (chiTildeOf D P c a))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinvl : B⁻¹ ≤ (t1 (chiTildeOf D P c a))⁻¹ :=
    inv_anti₀ (by linarith) ((le_abs_self _).trans ht1u)
  have ha0 : 0 < a := by linarith
  have e : a * deriv (chiTildeOf D P c) a = (t1 (chiTildeOf D P c a))⁻¹ * (a * sj1Of D P c t1 a) := by
    rw [hd1]; ring
  have hq : 0 < a * sj1Of D P c t1 a := mul_pos ha0 hs1
  have hε : epsA c a = lam c * a ^ (2 / 3 : ℝ) := rfl
  constructor
  · rw [← hε, e]
    have h1 : B⁻¹ * (a * sj1Of D P c t1 a) ≤ (t1 (chiTildeOf D P c a))⁻¹ * (a * sj1Of D P c t1 a) :=
      mul_le_mul_of_nonneg_right hinvl hq.le
    have h2 : epsA c a ≤ L * B * (B⁻¹ * (a * sj1Of D P c t1 a)) := by
      have : L * B * (B⁻¹ * (a * sj1Of D P c t1 a)) = L * (a * sj1Of D P c t1 a) := by field_simp
      rw [this]; exact hs2
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  · rw [← hε, e]
    calc (t1 (chiTildeOf D P c a))⁻¹ * (a * sj1Of D P c t1 a) ≤ 2 * (Cc * epsA c a) :=
          mul_le_mul hinvu hs3 hq.le (by norm_num)
      _ = _ := by ring


theorem chiTilde_gapOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ L c1 : ℝ, 0 < L ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 * (Nsplit P c : ℝ) →
      lam c * (b - a) ≤ L * b ^ (1 / 3 : ℝ) * (chiTildeOf D P c b - chiTildeOf D P c a) := by
  obtain ⟨L, U, c1d, hL, hU, hc1d, hd⟩ := chiTilde_deriv_two_sidedOf D P hν
  obtain ⟨C0, c1s, hc1s, hs⟩ := chiTildeOf_scaleHyp D P hν
  refine ⟨L, max c1d c1s, hL, hc1d.trans (le_max_left _ _), fun c hc a b ha hab hb => ?_⟩
  have hcd : c1d ≤ c := (le_max_left _ _).trans hc
  have hsc := hs c ((le_max_right _ _).trans hc)
  have hb0 : 0 < b := by linarith
  have hb3 : 0 < b ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hb0 _
  have hmono : ∀ t ∈ Icc a b, lam c / (L * b ^ (1 / 3 : ℝ)) ≤ deriv (chiTildeOf D P c) t := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    obtain ⟨h1, -⟩ := hd c hcd t ht1 (by linarith [ht.2])
    have hr : t ^ (2 / 3 : ℝ) = t * t ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_one_add' ht0.le (by norm_num)]; norm_num
    have hr2 : b ^ (1 / 3 : ℝ) * t ^ (-(1 / 3) : ℝ) ≥ 1 := by
      have : t ^ (-(1 / 3) : ℝ) = (t ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg ht0.le _
      rw [this, ← div_eq_mul_inv, ge_iff_le, one_le_div (Real.rpow_pos_of_pos ht0 _)]
      exact Real.rpow_le_rpow ht0.le ht.2 (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    have hl := lam_pos7 (by linarith : 0 < c)
    have hder0 : 0 ≤ deriv (chiTildeOf D P c) t := (hsc.pos t ht1).le
    have h1' : lam c * (t * t ^ (-(1 / 3) : ℝ)) ≤ L * (t * deriv (chiTildeOf D P c) t) := hr ▸ h1
    have h2 : lam c * t ^ (-(1 / 3) : ℝ) ≤ L * deriv (chiTildeOf D P c) t := by
      have : t * (lam c * t ^ (-(1 / 3) : ℝ)) ≤ t * (L * deriv (chiTildeOf D P c) t) := by nlinarith only [h1']
      exact le_of_mul_le_mul_left this ht0
    have hs0 : 0 ≤ lam c * t ^ (-(1 / 3) : ℝ) := by positivity
    have h3 : lam c ≤ b ^ (1 / 3 : ℝ) * (lam c * t ^ (-(1 / 3) : ℝ)) := by
      nlinarith only [hr2, hl]
    calc lam c ≤ b ^ (1 / 3 : ℝ) * (lam c * t ^ (-(1 / 3) : ℝ)) := h3
      _ ≤ b ^ (1 / 3 : ℝ) * (L * deriv (chiTildeOf D P c) t) := mul_le_mul_of_nonneg_left h2 hb3.le
      _ = _ := by ring
  have hdiff := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (f := chiTildeOf D P c)
    (fun t ht => (hsc.d0 t (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => (hsc.d0 t (by linarith [(interior_subset ht : t ∈ Icc a b).1])).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hsc.d0 t (by linarith [(interior_subset ht : t ∈ Icc a b).1])).deriv]
      exact hmono t (interior_subset ht)) a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  have hq : lam c / (L * b ^ (1 / 3 : ℝ)) * (b - a) ≤ chiTildeOf D P c b - chiTildeOf D P c a := hdiff
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hq
  linarith only [hq]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chiTilde_deriv_two_sidedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiTilde_deriv_two_sidedOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chiTilde_gapOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiTilde_gapOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
