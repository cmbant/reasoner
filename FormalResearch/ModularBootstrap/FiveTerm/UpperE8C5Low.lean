module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Curve
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Cut
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Site

/-!
# FIVE-U package E8, part 51: regular positive extension below `a_0` (step C5.2d, lower-end design)

The mid-band factor `1 - |a_1|/(κ s(a))` of `Υ` is positive only for `a ≥ a_0 > 1`, while `WeightOn` asks for positivity on all of `[1, A]`.
`pair_drift` only evaluates the weight on `[n/2, 3n/2]` for `n > n_0`, so a *scale-invariant* regular positive extension below `a_0` suffices:

* `WeightFrom a_0 A w ..`: the `WeightOn` hypotheses on `[a_0, A]` only;
* `wOn_extend_below`: there is `K ≥ 0` (absolute) such that for every `a_0 > 0`, `a_0 ≤ A`, a `WeightFrom a_0 A` function `w` with constant `C` has a
  `WOn A` extension `w̃` with constant `C K + C K² + C K`, equal to `w` on `[2 a_0, A]`.  `w̃(a) = w(a_0 h(a/a_0))`,
  `h(t) = t + θ(t)(1 - t)` (`θ = thetaCut`: `h = 1` for `t ≤ 1`, `h = t` for `t ≥ 2`, `1 ≤ h ≤ max(1, t)`), composed by `WOn.comp`.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1 FormalResearch.Special

/-- The `WeightOn` hypotheses on `[a_0, A]`. -/
structure WeightFrom (a0 A : ℝ) (w w1 w2 : ℝ → ℝ) (C : ℝ) : Prop where
  c0 : 0 ≤ C
  d0 : ∀ a : ℝ, a0 ≤ a → a ≤ A → HasDerivAt w (w1 a) a
  d1 : ∀ a : ℝ, a0 ≤ a → a ≤ A → HasDerivAt w1 (w2 a) a
  pos : ∀ a : ℝ, a0 ≤ a → a ≤ A → 0 < w a
  b1 : ∀ a : ℝ, a0 ≤ a → a ≤ A → |w1 a| ≤ C * w a / a
  b2 : ∀ a : ℝ, a0 ≤ a → a ≤ A → |w2 a| ≤ C * w a / a ^ 2

/-- Rescaling: `s ↦ w(a_0 s)` is `WOn (A/a_0)` with the same constant. -/
lemma WeightFrom.scale {a0 A : ℝ} {w w1 w2 : ℝ → ℝ} {C : ℝ} (ha0 : 0 < a0) (h : WeightFrom a0 A w w1 w2 C) :
    WOn (A / a0) (fun s => w (a0 * s)) C := by
  have hr : ∀ s : ℝ, 1 ≤ s → s ≤ A / a0 → a0 ≤ a0 * s ∧ a0 * s ≤ A := fun s hs hsA => by
    refine ⟨by nlinarith only [hs, ha0], ?_⟩
    rw [le_div_iff₀ ha0] at hsA; linarith only [hsA]
  refine ⟨fun s => a0 * w1 (a0 * s), fun s => a0 ^ 2 * w2 (a0 * s), h.c0, fun s hs hsA => ?_, fun s hs hsA => ?_,
    fun s hs hsA => h.pos _ (hr s hs hsA).1 (hr s hs hsA).2, fun s hs hsA => ?_, fun s hs hsA => ?_⟩
  · have := (h.d0 _ (hr s hs hsA).1 (hr s hs hsA).2).comp s ((hasDerivAt_id s).const_mul a0)
    refine this.congr_deriv ?_
    ring
  · have := ((h.d1 _ (hr s hs hsA).1 (hr s hs hsA).2).comp s ((hasDerivAt_id s).const_mul a0)).const_mul a0
    refine this.congr_deriv ?_
    ring
  · have hs0 : 0 < s := by linarith
    have := h.b1 _ (hr s hs hsA).1 (hr s hs hsA).2
    rw [abs_mul, abs_of_pos ha0]
    calc a0 * |w1 (a0 * s)| ≤ a0 * (C * w (a0 * s) / (a0 * s)) := by gcongr
      _ = C * w (a0 * s) / s := by field_simp
  · have hs0 : 0 < s := by linarith
    have := h.b2 _ (hr s hs hsA).1 (hr s hs hsA).2
    rw [abs_mul, abs_of_pos (pow_pos ha0 2)]
    calc a0 ^ 2 * |w2 (a0 * s)| ≤ a0 ^ 2 * (C * w (a0 * s) / (a0 * s) ^ 2) := by gcongr
      _ = C * w (a0 * s) / s ^ 2 := by field_simp

lemma thetaCut_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) : thetaCut t = 0 := by
  unfold thetaCut
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

/-- The regular map `h(t) = t + θ(t)(1 - t)`. -/
noncomputable def hCut (t : ℝ) : ℝ := t + thetaCut t * (1 - t)
noncomputable def hCut1 (t : ℝ) : ℝ := 1 + deriv thetaCut t * (1 - t) - thetaCut t
noncomputable def hCut2 (t : ℝ) : ℝ := deriv (deriv thetaCut) t * (1 - t) - 2 * deriv thetaCut t

lemma hCut_jets : ∃ Cx : ℝ, 0 ≤ Cx ∧ (∀ t : ℝ, HasDerivAt hCut (hCut1 t) t ∧ HasDerivAt hCut1 (hCut2 t) t) ∧
    ∀ t : ℝ, 0 < t → 1 ≤ hCut t ∧ hCut t ≤ max 1 t ∧ |hCut1 t| * t ≤ Cx * hCut t ∧ |hCut2 t| * t ^ 2 ≤ Cx * hCut t ∧
      (2 ≤ t → hCut t = t) := by
  obtain ⟨B, hB, hj, hz, hb⟩ := thetaCut_jet
  refine ⟨14 * B + 4, by linarith, fun t => ⟨?_, ?_⟩, fun t ht => ?_⟩
  · have e1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
    have e3 := (hasDerivAt_id' t).add ((hj t).1.mul e1)
    show HasDerivAt (fun y => y + thetaCut y * (1 - y)) _ t
    refine e3.congr_deriv ?_
    unfold hCut1; ring
  · have e1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
    have e5 := ((hasDerivAt_const t (1 : ℝ)).add ((hj t).2.1.mul e1)).sub (hj t).1
    show HasDerivAt (fun y => 1 + deriv thetaCut y * (1 - y) - thetaCut y) _ t
    refine e5.congr_deriv ?_
    unfold hCut2; ring
  · obtain ⟨hθ0, hθ1⟩ := thetaCut_mem' t
    obtain ⟨b1, b2, -⟩ := hb t
    have hCx1 : 1 ≤ 14 * B + 4 := by linarith
    have hh : hCut t = t + thetaCut t * (1 - t) := rfl
    have h1 : hCut1 t = 1 + deriv thetaCut t * (1 - t) - thetaCut t := rfl
    have h2 : hCut2 t = deriv (deriv thetaCut) t * (1 - t) - 2 * deriv thetaCut t := rfl
    have h2t : 2 ≤ t → hCut t = t := fun h => by rw [hh, thetaCut_zero_of_two_le h]; ring
    have hlow : t < 1 → hCut t = 1 := fun h => by rw [hh, thetaCut_one_of_le h.le]; ring
    refine ⟨?_, ?_, ?_, ?_, h2t⟩ <;> rcases lt_or_ge t 1 with h | h
    · rw [hh, thetaCut_one_of_le h.le]; linarith
    · rw [hh]; nlinarith only [h, hθ1, mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hθ1)]
    · rw [hh, thetaCut_one_of_le h.le]; simp [h.le]
    · rw [hh]
      have : thetaCut t * (1 - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 (by linarith)
      exact le_max_of_le_right (by linarith)
    · obtain ⟨z1, z2, -⟩ := hz t (Or.inl h)
      rw [h1, z1, thetaCut_one_of_le h.le, hlow h]; simp; linarith
    · rcases lt_or_ge 2 t with h' | h'
      · obtain ⟨z1, z2, -⟩ := hz t (Or.inr h')
        rw [h1, z1, thetaCut_zero_of_two_le h'.le, h2t h'.le]
        simp
        nlinarith only [h', hCx1]
      · have hh1 : 1 ≤ hCut t := by rw [hh]; nlinarith only [h, hθ1, mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hθ1)]
        have a1 : |deriv thetaCut t * (1 - t)| ≤ B := by
          rw [abs_mul]
          have : |1 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          nlinarith only [b1, this, abs_nonneg (deriv thetaCut t), abs_nonneg (1 - t), hB]
        have a2 : |hCut1 t| ≤ B + 2 := by
          rw [h1]
          have := abs_le.mp a1
          rw [abs_le]; constructor <;> linarith only [this, hθ0, hθ1]
        have : |hCut1 t| * t ≤ (B + 2) * 2 := by nlinarith only [a2, h', abs_nonneg (hCut1 t)]
        nlinarith only [this, hh1, hB]
    · obtain ⟨z1, z2, -⟩ := hz t (Or.inl h)
      rw [h2, z1, z2, hlow h]; simp; linarith
    · rcases lt_or_ge 2 t with h' | h'
      · obtain ⟨z1, z2, -⟩ := hz t (Or.inr h')
        rw [h2, z1, z2, h2t h'.le]; simp; nlinarith only [ht, hCx1]
      · have hh1 : 1 ≤ hCut t := by rw [hh]; nlinarith only [h, hθ1, mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hθ1)]
        have a1 : |deriv (deriv thetaCut) t * (1 - t)| ≤ B := by
          rw [abs_mul]
          have : |1 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          nlinarith only [b2, this, abs_nonneg (deriv (deriv thetaCut) t), abs_nonneg (1 - t), hB]
        have a2 : |hCut2 t| ≤ 3 * B := by
          rw [h2]
          have c1 := abs_le.mp a1
          have c2 := abs_le.mp b1
          rw [abs_le]; constructor <;> linarith only [c1.1, c1.2, c2.1, c2.2, hB]
        have : |hCut2 t| * t ^ 2 ≤ 3 * B * 4 := by
          have h4 : t ^ 2 ≤ 4 := by nlinarith only [h', h]
          nlinarith only [a2, h4, abs_nonneg (hCut2 t), hB]
        nlinarith only [this, hh1, hB]

/-- **Regular positive extension below `a_0`** (absolute constant `K`, independent of `a_0`). -/
theorem wOn_extend_below : ∃ K : ℝ, 0 ≤ K ∧ ∀ (a0 A C : ℝ) (w w1 w2 : ℝ → ℝ), 0 < a0 → a0 ≤ A →
    WeightFrom a0 A w w1 w2 C → ∃ wt : ℝ → ℝ, WOn A wt (C * K + C * K ^ 2 + C * K) ∧
      ∀ a : ℝ, 2 * a0 ≤ a → wt a = w a := by
  obtain ⟨Cx, hCx, hj, hb⟩ := hCut_jets
  refine ⟨Cx, hCx, fun a0 A C w w1 w2 ha0 ha0A h => ⟨fun a => w (a0 * hCut (a / a0)), ?_, fun a ha => ?_⟩⟩
  · have hf := h.scale ha0
    have hrange : ∀ a : ℝ, 1 ≤ a → a ≤ A → 1 ≤ hCut (a / a0) ∧ hCut (a / a0) ≤ A / a0 := fun a ha haA => by
      have ht : 0 < a / a0 := div_pos (by linarith) ha0
      obtain ⟨b1, b2, -⟩ := hb _ ht
      refine ⟨b1, b2.trans (max_le ?_ ?_)⟩
      · rw [le_div_iff₀ ha0]; linarith
      · exact div_le_div_of_nonneg_right haA ha0.le
    have hd : ∀ a : ℝ, HasDerivAt (fun a => hCut (a / a0)) (hCut1 (a / a0) / a0) a := fun a => by
      have := (hj (a / a0)).1.comp a ((hasDerivAt_id a).div_const a0)
      exact this.congr_deriv (by simp [div_eq_mul_inv])
    have hd1 : ∀ a : ℝ, HasDerivAt (fun a => hCut1 (a / a0) / a0) (hCut2 (a / a0) / a0 ^ 2) a := fun a => by
      have := ((hj (a / a0)).2.comp a ((hasDerivAt_id a).div_const a0)).div_const a0
      exact this.congr_deriv (by simp [div_eq_mul_inv]; ring)
    have := WOn.comp (x := fun a => hCut (a / a0)) (x1 := fun a => hCut1 (a / a0) / a0)
      (x2 := fun a => hCut2 (a / a0) / a0 ^ 2) hf hCx hrange (fun a _ _ => hd a) (fun a _ _ => hd1 a)
      (fun a ha haA => ?_) (fun a ha haA => ?_)
    · exact this
    · have ht : 0 < a / a0 := div_pos (by linarith) ha0
      obtain ⟨b1, -, b3, -⟩ := hb _ ht
      rw [abs_div, abs_of_pos ha0, div_le_iff₀ ha0]
      have : a / a0 * a0 = a := by field_simp
      calc |hCut1 (a / a0)| = |hCut1 (a / a0)| * (a / a0) / (a / a0) := by field_simp
        _ ≤ Cx * hCut (a / a0) / (a / a0) := by gcongr
        _ = Cx * hCut (a / a0) / a * a0 := by field_simp
    · have ht : 0 < a / a0 := div_pos (by linarith) ha0
      obtain ⟨b1, -, -, b4, -⟩ := hb _ ht
      rw [abs_div, abs_of_pos (pow_pos ha0 2), div_le_iff₀ (pow_pos ha0 2)]
      calc |hCut2 (a / a0)| = |hCut2 (a / a0)| * (a / a0) ^ 2 / (a / a0) ^ 2 := by field_simp
        _ ≤ Cx * hCut (a / a0) / (a / a0) ^ 2 := by gcongr
        _ = Cx * hCut (a / a0) / a ^ 2 * a0 ^ 2 := by field_simp
  · have ht : 2 ≤ a / a0 := by rw [le_div_iff₀ ha0]; linarith
    obtain ⟨-, -, -, -, h2⟩ := hb _ (by linarith)
    show w (a0 * hCut (a / a0)) = w a
    rw [h2 ht]
    congr 1
    field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.wOn_extend_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wOn_extend_below

/-- **The factor `1 - |a_1|/(κ s(a))` of `Υ`** (`|a_1| = κ s(1)`) is a `WeightFrom a_0` function for an absolute `a_0 ≥ 1`. -/
theorem upsFactor_from : ∃ a0 C : ℝ, 1 ≤ a0 ∧ 0 ≤ C ∧ ∀ A : ℝ, ∃ g1 g2 : ℝ → ℝ,
    WeightFrom a0 A (fun a => 1 - airySite 1 / airySite a) g1 g2 C := by
  obtain ⟨Cs, hCs⟩ := airySite_wOn
  obtain ⟨c, hc, hlow⟩ := airySite_lower
  have hs1 : 0 < airySite 1 := by
    have := hlow 1 le_rfl
    simp at this
    linarith
  set σ1 := airySite 1 with hσ1
  set a0 : ℝ := max 1 ((2 * σ1 / c) ^ (3 / 2 : ℝ)) with ha0
  have hCs0 : 0 ≤ Cs := (hCs 1).c0
  have hbig : ∀ a : ℝ, a0 ≤ a → 2 * σ1 ≤ airySite a := fun a ha => by
    have h1 : (2 * σ1 / c) ^ (3 / 2 : ℝ) ≤ a := (le_max_right _ _).trans ha
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    have h3 := hlow a (by linarith [le_max_left (1 : ℝ) ((2 * σ1 / c) ^ (3 / 2 : ℝ))])
    rw [div_le_iff₀ hc] at h2
    linarith only [h2, h3]
  refine ⟨a0, Cs + 2 * Cs ^ 2, le_max_left _ _, by positivity, fun A => ?_⟩
  obtain ⟨s1, s2, hs⟩ := hCs A
  refine ⟨fun a => σ1 * s1 a / airySite a ^ 2, fun a => σ1 * s2 a / airySite a ^ 2 - 2 * (σ1 * s1 a ^ 2) / airySite a ^ 3, ?_⟩
  have hs1' : ∀ a : ℝ, a0 ≤ a → a ≤ A → 1 ≤ a := fun a ha _ => le_trans (le_max_left _ _) ha
  have hpos : ∀ a : ℝ, a0 ≤ a → a ≤ A → 0 < airySite a := fun a ha haA => hs.pos a (hs1' a ha haA) haA
  refine ⟨by positivity, fun a ha haA => ?_, fun a ha haA => ?_, fun a ha haA => ?_, fun a ha haA => ?_, fun a ha haA => ?_⟩
  · have hu := hpos a ha haA
    have := ((hasDerivAt_const a σ1).div (hs.d0 a (hs1' a ha haA) haA) hu.ne').const_sub 1
    refine this.congr_deriv ?_
    field_simp
    ring
  · have hu := hpos a ha haA
    have h1 := ((hs.d1 a (hs1' a ha haA) haA).const_mul σ1).div ((hs.d0 a (hs1' a ha haA) haA).pow 2) (by simp [hu.ne'])
    refine h1.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  · have hu := hpos a ha haA
    have := hbig a ha
    have : σ1 / airySite a ≤ 1 / 2 := by rw [div_le_iff₀ hu]; linarith
    linarith
  · have ha1 := hs1' a ha haA
    have ha0' : 0 < a := by linarith
    have hu := hpos a ha haA
    have hq : σ1 / airySite a ≤ 1 / 2 := by rw [div_le_iff₀ hu]; linarith [hbig a ha]
    have hq0 : 0 ≤ σ1 / airySite a := by positivity
    have hb := hs.b1 a ha1 haA
    have e : |σ1 * s1 a / airySite a ^ 2| = σ1 / airySite a * (|s1 a| / airySite a) := by
      rw [abs_div, abs_mul, abs_of_pos hs1, abs_of_pos (pow_pos hu 2)]; field_simp
    rw [e]
    have h2 : |s1 a| / airySite a ≤ Cs / a := by
      rw [div_le_iff₀ hu]
      calc |s1 a| ≤ Cs * airySite a / a := hb
        _ = Cs / a * airySite a := by ring
    calc σ1 / airySite a * (|s1 a| / airySite a) ≤ 1 / 2 * (Cs / a) :=
          mul_le_mul hq h2 (by positivity) (by norm_num)
      _ ≤ (Cs + 2 * Cs ^ 2) * (1 - σ1 / airySite a) / a := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right ha0']
          nlinarith only [hq, hCs0, sq_nonneg Cs]
  · have ha1 := hs1' a ha haA
    have ha0' : 0 < a := by linarith
    have hu := hpos a ha haA
    have hq : σ1 / airySite a ≤ 1 / 2 := by rw [div_le_iff₀ hu]; linarith [hbig a ha]
    have hq0 : 0 ≤ σ1 / airySite a := by positivity
    have hb1 := hs.b1 a ha1 haA
    have hb2 := hs.b2 a ha1 haA
    have h1 : |s1 a| / airySite a ≤ Cs / a := by
      rw [div_le_iff₀ hu]
      calc |s1 a| ≤ Cs * airySite a / a := hb1
        _ = Cs / a * airySite a := by ring
    have h2 : |s2 a| / airySite a ≤ Cs / a ^ 2 := by
      rw [div_le_iff₀ hu]
      calc |s2 a| ≤ Cs * airySite a / a ^ 2 := hb2
        _ = Cs / a ^ 2 * airySite a := by ring
    set q := σ1 / airySite a with hqd
    have e1 : σ1 * s2 a / airySite a ^ 2 = q * (s2 a / airySite a) := by rw [hqd]; field_simp
    have e2 : 2 * (σ1 * s1 a ^ 2) / airySite a ^ 3 = 2 * q * (s1 a / airySite a) ^ 2 := by rw [hqd]; field_simp
    rw [e1, e2]
    have t1 : |q * (s2 a / airySite a)| ≤ 1 / 2 * (Cs / a ^ 2) := by
      rw [abs_mul, abs_of_nonneg hq0, abs_div, abs_of_pos hu]
      exact mul_le_mul hq h2 (by positivity) (by norm_num)
    have t2 : |2 * q * (s1 a / airySite a) ^ 2| ≤ Cs ^ 2 / a ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * q), abs_pow, abs_div, abs_of_pos hu]
      have : (|s1 a| / airySite a) ^ 2 ≤ (Cs / a) ^ 2 := by gcongr
      calc 2 * q * (|s1 a| / airySite a) ^ 2 ≤ 1 * (Cs / a) ^ 2 :=
            mul_le_mul (by linarith) this (by positivity) (by norm_num)
        _ = Cs ^ 2 / a ^ 2 := by ring
    calc |q * (s2 a / airySite a) - 2 * q * (s1 a / airySite a) ^ 2|
        ≤ |q * (s2 a / airySite a)| + |2 * q * (s1 a / airySite a) ^ 2| := abs_sub _ _
      _ ≤ 1 / 2 * (Cs / a ^ 2) + Cs ^ 2 / a ^ 2 := add_le_add t1 t2
      _ ≤ (Cs + 2 * Cs ^ 2) * (1 - q) / a ^ 2 := by
          have : 1 / 2 * (Cs / a ^ 2) + Cs ^ 2 / a ^ 2 = (Cs / 2 + Cs ^ 2) / a ^ 2 := by ring
          rw [this, div_le_div_iff_of_pos_right (by positivity)]
          nlinarith only [hq, hCs0, sq_nonneg Cs]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.upsFactor_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upsFactor_from

/-- **The `Υ` factor on all of `[1, A]`**: a `WOn A` function (absolute constant) equal to `1 - |a_1|/(κ s(a))` for `a ≥ 2 a_0`. -/
theorem upsFactor_wOn : ∃ a0 K : ℝ, 1 ≤ a0 ∧ 0 ≤ K ∧ ∀ A : ℝ, a0 ≤ A → ∃ gt : ℝ → ℝ, WOn A gt K ∧
    ∀ a : ℝ, 2 * a0 ≤ a → gt a = 1 - airySite 1 / airySite a := by
  obtain ⟨a0, C, ha0, hC, hg⟩ := upsFactor_from
  obtain ⟨K0, hK0, hext⟩ := wOn_extend_below
  refine ⟨a0, C * K0 + C * K0 ^ 2 + C * K0, ha0, by positivity, fun A hA => ?_⟩
  obtain ⟨g1, g2, h⟩ := hg A
  obtain ⟨gt, h1, h2⟩ := hext a0 A C _ g1 g2 (by linarith) hA h
  exact ⟨gt, h1, h2⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.upsFactor_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upsFactor_wOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
