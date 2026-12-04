module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Prod
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Pos
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Site
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5MidClose

/-!
# FIVE-U assembly A4: `E8cellFirst` (the slope floor of the window product on cell 1)

For `|a_1| + d ≤ v ≤ (|a_1| + |a_2|)/2`: `Re W_D^tip(-v; d) ≥ C⁻¹ (v - |a_1| - d)`.  Route: the generic branch of `airyWindowProd`
(`W(-v) = Ai(-v)² (v - |a_1| - d)/(v - |a_1|)² · T(-v)`, `T = airyProdTail 1`; at `v = |a_1|` the removable branch
`Ai'(a_1)² (-d) T`), `Ai(-v)² ≥ c_A (v - |a_1|)²` (`airy_ratio_lower`), and `‖T - 1‖ ≤ 1/2` (`tail_close` with the site
bounds of `site_data3`: every factor is within `G λ k^{-4/3}` of `1` since `|v + a_k| ≥ β k^{2/3}` on cell 1).  Class: proved.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4First

open FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Window UpperDesign UpperE8 UpperA4Prod

/-- `β = (5/2)(|a_2| - |a_1|)/(2|a_2|)`: `|v + a_k| ≥ β k^{2/3}` for `v ≤ (|a_1|+|a_2|)/2`, `k ≥ 2`. -/
noncomputable def betaF : ℝ := (|airyZero 2| - |airyZero 1|) / (2 * |airyZero 2|) * (5 / 2)

/-- `∑_{k ≥ 2} k^{-4/3}`. -/
noncomputable def Zsum : ℝ := ∑' m : ℕ, (((1 + 1 + m : ℕ) : ℝ)) ^ (-(4 / 3) : ℝ)

/-- The constant of the site bound. -/
noncomputable def Gc (Cs : ℝ) : ℝ := 2 * Cs / betaF + (Cs ^ 2 + Cs) / betaF ^ 2

lemma betaF_pos : 0 < betaF := by
  have h : airyZero 2 < airyZero 1 := airyZero_lt_of_lt le_rfl (by norm_num)
  unfold betaF
  rw [abs_of_neg (airyZero_neg 1), abs_of_neg (airyZero_neg 2)]
  have : 0 < -airyZero 2 := by linarith only [airyZero_neg 2]
  have : 0 < -airyZero 2 - -airyZero 1 := by linarith only [h]
  positivity

lemma Gc_nonneg {Cs : ℝ} (hCs : 0 ≤ Cs) : 0 ≤ Gc Cs := by
  have := betaF_pos
  unfold Gc; positivity

lemma Zsum_nonneg : 0 ≤ Zsum := tsum_nonneg fun m => by positivity

lemma summable_k43 : Summable fun m : ℕ => (((1 + 1 + m : ℕ) : ℝ)) ^ (-(4 / 3) : ℝ) := by
  have h := (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-(4 / 3) : ℝ) < -1))
  refine h.congr fun m => ?_
  simp only [show 1 + 1 + m = m + 2 by omega]

/-- The real bound of one factor. -/
lemma site_bound {δ x e Cs l β y : ℝ} (hy : 1 ≤ y) (hβ : 0 < β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Cs * l * y⁻¹)
    (hCs : 0 ≤ Cs) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (he : e ^ 2 ≤ Cs * l) (hx : β * y ≤ |x|) :
    2 * δ / |x| + (δ ^ 2 + |e| ^ 2) / |x| ^ 2 ≤ (2 * Cs / β + (Cs ^ 2 + Cs) / β ^ 2) * l * (y ^ 2)⁻¹ := by
  have hy0 : 0 < y := by linarith only [hy]
  have hX : 0 < β * y := by positivity
  have hX' : 0 < |x| := lt_of_lt_of_le hX hx
  have hyi : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
  have h1 : 2 * δ / |x| ≤ 2 * Cs / β * l * (y ^ 2)⁻¹ := by
    calc 2 * δ / |x| ≤ 2 * (Cs * l * y⁻¹) / (β * y) := by
          refine div_le_div₀ (by positivity) (by linarith only [hδ]) hX hx
      _ = 2 * Cs / β * l * (y ^ 2)⁻¹ := by field_simp
  have h2 : (δ ^ 2 + |e| ^ 2) / |x| ^ 2 ≤ (Cs ^ 2 + Cs) / β ^ 2 * l * (y ^ 2)⁻¹ := by
    have hδ2 : δ ^ 2 ≤ Cs ^ 2 * l := by
      have := pow_le_pow_left₀ hδ0 hδ 2
      have hb : (Cs * l * y⁻¹) ^ 2 ≤ Cs ^ 2 * l := by
        have : (Cs * l * y⁻¹) ^ 2 = Cs ^ 2 * (l * l * (y⁻¹) ^ 2) := by ring
        rw [this]
        have hy2 : (y⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hyi
        have : l * l * (y⁻¹) ^ 2 ≤ l := by nlinarith only [hl0, hl1, hy2, mul_nonneg hl0 hl0, sq_nonneg (y⁻¹)]
        nlinarith only [this, sq_nonneg Cs]
      linarith only [this, hb]
    have hee : |e| ^ 2 ≤ Cs * l := by rw [sq_abs]; exact he
    calc (δ ^ 2 + |e| ^ 2) / |x| ^ 2 ≤ (Cs ^ 2 * l + Cs * l) / (β * y) ^ 2 := by
          refine div_le_div₀ (by positivity) (by linarith only [hδ2, hee]) (by positivity) ?_
          exact pow_le_pow_left₀ hX.le hx 2
      _ = (Cs ^ 2 + Cs) / β ^ 2 * l * (y ^ 2)⁻¹ := by field_simp
  have : (2 * Cs / β + (Cs ^ 2 + Cs) / β ^ 2) * l * (y ^ 2)⁻¹ =
      2 * Cs / β * l * (y ^ 2)⁻¹ + (Cs ^ 2 + Cs) / β ^ 2 * l * (y ^ 2)⁻¹ := by ring
  linarith only [h1, h2, this]

/-- The factorisation of `W` on cell 1: `W(-v) = pref · T(-v)` with `pref ≥ c_A (v - |a_1| - d)`. -/
lemma wtip_first_pref_gen {cA : ℝ} (hcA : 0 < cA)
    (hrat : ∀ v : ℝ, |airyZero 1| / 2 ≤ v → v ≤ (|airyZero 1| + |airyZero 2|) / 2 →
      cA * (v - |airyZero 1|) ^ 2 ≤ airyAi (-v) ^ 2)
    (hder : cA ≤ airyAi' (airyZero 1) ^ 2) (u e : ℕ → ℝ) (d v : ℝ)
    (hv1 : |airyZero 1| + d ≤ v) (hv2 : v ≤ (|airyZero 1| + |airyZero 2|) / 2) (hd : |d| ≤ |airyZero 1| / 2) :
    ∃ pref : ℝ, airyWindowProd 1 (airyZero 1 - d) u e ((-v : ℝ) : ℂ) =
        (pref : ℂ) * airyProdTail 1 u e ((-v : ℝ) : ℂ) ∧
      cA * (v - |airyZero 1| - d) ≤ pref := by
  have h1 : airyZero 1 < 0 := airyZero_neg 1
  have h2 : airyZero 2 < airyZero 1 := airyZero_lt_of_lt le_rfl (by norm_num)
  have ha1 : |airyZero 1| = -airyZero 1 := abs_of_neg h1
  have ha2 : |airyZero 2| = -airyZero 2 := abs_of_neg (airyZero_neg 2)
  have hdd := abs_le.mp hd
  have hvlo : |airyZero 1| / 2 ≤ v := by linarith only [hv1, hdd.1]
  have hnn : 0 ≤ v - |airyZero 1| - d := by linarith only [hv1]
  by_cases hva : v = |airyZero 1|
  · have hu : ((-v : ℝ) : ℂ) = (airyZero 1 : ℂ) := by
      rw [hva, ha1]; push_cast; ring
    refine ⟨-(airyAi' (airyZero 1) ^ 2 * d), ?_, ?_⟩
    · rw [hu, Upper.Window.airyWindowProd_at_airyZero_le 1 (airyZero 1 - d) _ _ (n := 1) le_rfl le_rfl,
        deriv_airyAiC_ofReal]
      simp only [Finset.Icc_self, Finset.erase_singleton, Finset.prod_empty, div_one]
      push_cast
      ring
    · have : v - |airyZero 1| - d = -d := by rw [hva]; ring
      rw [this]
      have : 0 ≤ -d := by linarith only [hv1, hva]
      nlinarith only [hder, this]
  · have hne : ∀ n : ℕ, 1 ≤ n → ((-v : ℝ) : ℂ) ≠ (airyZero n : ℂ) := by
      intro n hn h
      have h' : -v = airyZero n := Complex.ofReal_injective h
      rcases Nat.lt_or_ge 1 n with hn1 | hn1
      · have : airyZero n ≤ airyZero 2 := by
          rcases (show n = 2 ∨ 2 < n by omega) with h3 | h3
          · rw [h3]
          · exact (airyZero_lt_of_lt (n := 2) (m := n) (by norm_num) h3).le
        rw [ha2, ha1] at hv2
        linarith only [this, h', hv2, h2]
      · have : n = 1 := le_antisymm hn1 hn
        subst this
        exact hva (by rw [ha1]; linarith only [h'])
    have hvne : v - |airyZero 1| ≠ 0 := sub_ne_zero.mpr hva
    refine ⟨airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2), ?_, ?_⟩
    · rw [Upper.Window.airyWindowProd_eq_of_ne _ _ _ _ hne, airyAiC_ofReal]
      simp only [Finset.Icc_self, Finset.prod_singleton]
      have hv' : v - |airyZero 1| = v + airyZero 1 := by rw [ha1]; ring
      have hne' : v + airyZero 1 ≠ 0 := by rw [← hv']; exact hvne
      have hne'' : ((v : ℂ) + (airyZero 1 : ℂ)) ≠ 0 := by exact_mod_cast hne'
      rw [hv']
      congr 1
      push_cast
      have e1 : (-(v : ℂ) - (airyZero 1 : ℂ)) ^ 2 = ((v : ℂ) + (airyZero 1 : ℂ)) ^ 2 := by ring
      rw [e1]
      ring
    · have hr := hrat v hvlo hv2
      have hsq : 0 < (v - |airyZero 1|) ^ 2 := by positivity
      rw [mul_div_assoc', le_div_iff₀ hsq]
      nlinarith only [hr, hnn, mul_le_mul_of_nonneg_right hr hnn]

/-- The Virasoro form of `wtip_first_pref_gen`. -/
lemma wtip_first_pref {cA : ℝ} (hcA : 0 < cA)
    (hrat : ∀ v : ℝ, |airyZero 1| / 2 ≤ v → v ≤ (|airyZero 1| + |airyZero 2|) / 2 →
      cA * (v - |airyZero 1|) ^ 2 ≤ airyAi (-v) ^ 2)
    (hder : cA ≤ airyAi' (airyZero 1) ^ 2) (P : UpperParams) (c d v : ℝ)
    (hv1 : |airyZero 1| + d ≤ v) (hv2 : v ≤ (|airyZero 1| + |airyZero 2|) / 2) (hd : |d| ≤ |airyZero 1| / 2) :
    ∃ pref : ℝ, Wtip P c d ((-v : ℝ) : ℂ) =
        (pref : ℂ) * airyProdTail 1 (uSite P.toCutoffParams c) (epsU P c) ((-v : ℝ) : ℂ) ∧
      cA * (v - |airyZero 1| - d) ≤ pref :=
  wtip_first_pref_gen hcA hrat hder (uSite P.toCutoffParams c) (epsU P c) d v hv1 hv2 hd

/-- On cell 1 the window tail is within `1/2` of `1`. -/
theorem wtip_first_tail_gen {c v Cs : ℝ} (hCs : 0 ≤ Cs) (u e : ℕ → ℝ)
    (hH : AiryProdTailHypothesis 1 u e)
    (hdisp : ∀ k : ℕ, 2 ≤ k → |airyZero k - u k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hAe : ∀ k : ℕ, 2 ≤ k → e k ^ 2 ≤ Cs * lam c) (hl0 : 0 ≤ lam c) (hl1 : lam c ≤ 1)
    (hlS : Gc Cs * lam c * Zsum ≤ 1 / 4) (hv2 : v ≤ (|airyZero 1| + |airyZero 2|) / 2) :
    ‖airyProdTail 1 u e ((-v : ℝ) : ℂ) - 1‖ ≤ 1 / 2 := by
  have h1 : airyZero 1 < 0 := airyZero_neg 1
  have h2 : airyZero 2 < airyZero 1 := airyZero_lt_of_lt le_rfl (by norm_num)
  have ha1 : |airyZero 1| = -airyZero 1 := abs_of_neg h1
  have ha2 : |airyZero 2| = -airyZero 2 := abs_of_neg (airyZero_neg 2)
  have hA2 : 0 < -airyZero 2 := by linarith only [airyZero_neg 2]
  have hβ := betaF_pos
  -- the lower bound of `|v + a_k|`
  have hx : ∀ k : ℕ, 2 ≤ k → betaF * (k : ℝ) ^ (2 / 3 : ℝ) ≤ |-v - airyZero k| := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have habs := (airyZero_abs_bounds hk).1
    have hak : -airyZero 2 ≤ -airyZero k := by
      rcases (show k = 2 ∨ 2 < k by omega) with h | h
      · rw [h]
      · have := (airyZero_lt_of_lt (n := 2) (m := k) (by norm_num) h).le
        linarith only [this]
    have hxk : -v - airyZero k = -airyZero k - v := by ring
    rw [hxk, abs_of_nonneg (by rw [ha1, ha2] at hv2; linarith only [hv2, hak, h2, h1])]
    set θ : ℝ := (|airyZero 2| - |airyZero 1|) / (2 * |airyZero 2|) with hθ
    have hA2' : 0 < |airyZero 2| := by rw [ha2]; exact hA2
    have key : |airyZero 2| * (1 - θ) = (|airyZero 1| + |airyZero 2|) / 2 := by
      rw [hθ]; field_simp; ring
    have hθ0 : 0 ≤ 1 - θ := by
      have : 0 < (|airyZero 1| + |airyZero 2|) / 2 := by rw [ha1, ha2]; linarith only [h1, hA2]
      nlinarith only [key, this, hA2']
    have hθp : 0 ≤ θ := by
      rw [hθ]
      have : 0 ≤ |airyZero 2| - |airyZero 1| := by rw [ha1, ha2]; linarith only [h2]
      positivity
    have hak' : |airyZero 2| ≤ -airyZero k := by rw [ha2]; exact hak
    have hfin : θ * (-airyZero k) ≤ -airyZero k - v := by
      nlinarith only [key, hak', hθ0, hv2]
    have habs' : 5 / 2 * (k : ℝ) ^ (2 / 3 : ℝ) ≤ -airyZero k := by
      have := habs; norm_num at this ⊢; linarith only [this]
    calc betaF * (k : ℝ) ^ (2 / 3 : ℝ) = θ * (5 / 2 * (k : ℝ) ^ (2 / 3 : ℝ)) := by
          unfold betaF; rw [← hθ]; ring
      _ ≤ θ * (-airyZero k) := mul_le_mul_of_nonneg_left habs' hθp
      _ ≤ _ := hfin
  have hne : ∀ k : ℕ, 1 < k → -v ≠ airyZero k := by
    intro k hk h
    have h0 := hx k (by omega)
    rw [h, sub_self, abs_zero] at h0
    have hp : 0 < betaF * (k : ℝ) ^ (2 / 3 : ℝ) := by
      have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      positivity
    linarith only [hp, h0]
  set g : ℕ → ℝ := fun m => Gc Cs * lam c * (((1 + 1 + m : ℕ) : ℝ)) ^ (-(4 / 3) : ℝ) with hg
  have hgs : Summable g := summable_k43.mul_left _
  have hsum : ∑' m, g m = Gc Cs * lam c * Zsum := by
    simp only [hg, Zsum]; rw [tsum_mul_left]
  have hb : ∀ m : ℕ, |((-v - u (1 + 1 + m)) ^ 2 + e (1 + 1 + m) ^ 2) /
      (-v - airyZero (1 + 1 + m)) ^ 2 - 1| ≤ g m := by
    intro m
    set k : ℕ := 1 + 1 + m with hk
    have hk2 : 2 ≤ k := by omega
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hnev : -v ≠ airyZero k := hne k (by omega)
    refine (realFactor_sub_one_le hnev).trans ?_
    set y : ℝ := (k : ℝ) ^ (2 / 3 : ℝ) with hy
    have hy1 : 1 ≤ y := Real.one_le_rpow hk1 (by norm_num)
    have hy2 : (y ^ 2)⁻¹ = (k : ℝ) ^ (-(4 / 3) : ℝ) := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le, ← Real.rpow_neg (by positivity)]
      norm_num
    have hyi : y⁻¹ = (k : ℝ) ^ (-(2 / 3) : ℝ) := by
      rw [hy, ← Real.rpow_neg hk0.le]
    have hsb := site_bound (δ := |airyZero k - u k|) (x := -v - airyZero k)
      (e := e k) (Cs := Cs) (l := lam c) (β := betaF) (y := y) hy1 hβ (abs_nonneg _)
      (by rw [hyi]; exact hdisp k hk2) hCs hl0 hl1 (hAe k hk2) (hx k hk2)
    rw [hy2] at hsb
    simpa only [hg, Gc, hk] using hsb
  have hS4 : Gc Cs * lam c * Zsum ≤ 1 / 4 := hlS
  have hcl := tail_close hH hne hgs hb (S := Gc Cs * lam c * Zsum) hsum.le
  have hSnn : 0 ≤ Gc Cs * lam c * Zsum := by
    rw [← hsum]
    exact tsum_nonneg fun m => mul_nonneg (mul_nonneg (Gc_nonneg hCs) hl0) (by positivity)
  have := Real.abs_exp_sub_one_le (x := Gc Cs * lam c * Zsum) (by rw [abs_of_nonneg hSnn]; linarith only [hS4])
  rw [abs_of_nonneg hSnn] at this
  have h3 := le_abs_self (Real.exp (Gc Cs * lam c * Zsum) - 1)
  linarith only [hcl, this, h3, hS4]

/-- The Virasoro form of `wtip_first_tail_gen`. -/
theorem wtip_first_tail {P : UpperParams} {c d v Cs : ℝ} (hCs : 0 ≤ Cs)
    (hdisp : ∀ k : ℕ, 2 ≤ k →
      |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hAe : ∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) (hl0 : 0 ≤ lam c) (hl1 : lam c ≤ 1)
    (hlS : Gc Cs * lam c * Zsum ≤ 1 / 4) (hv2 : v ≤ (|airyZero 1| + |airyZero 2|) / 2) :
    ‖airyProdTail 1 (uSite P.toCutoffParams c) (epsU P c) ((-v : ℝ) : ℂ) - 1‖ ≤ 1 / 2 :=
  wtip_first_tail_gen hCs (uSite P.toCutoffParams c) (epsU P c) (wtip_tail_hyp P c) hdisp hAe hl0 hl1 hlS hv2

/-- `Re W(-v) ≥ (c_A/2)(v - |a_1| - d)` on cell 1. -/
theorem wtip_first_ge_gen {cA : ℝ} (hcA : 0 < cA)
    (hrat : ∀ v : ℝ, |airyZero 1| / 2 ≤ v → v ≤ (|airyZero 1| + |airyZero 2|) / 2 →
      cA * (v - |airyZero 1|) ^ 2 ≤ airyAi (-v) ^ 2)
    (hder : cA ≤ airyAi' (airyZero 1) ^ 2) {c d v Cs : ℝ} (u e : ℕ → ℝ)
    (hH : AiryProdTailHypothesis 1 u e) (hCs : 0 ≤ Cs)
    (hdisp : ∀ k : ℕ, 2 ≤ k → |airyZero k - u k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hAe : ∀ k : ℕ, 2 ≤ k → e k ^ 2 ≤ Cs * lam c) (hl0 : 0 ≤ lam c) (hl1 : lam c ≤ 1)
    (hlS : Gc Cs * lam c * Zsum ≤ 1 / 4)
    (hv1 : |airyZero 1| + d ≤ v) (hv2 : v ≤ (|airyZero 1| + |airyZero 2|) / 2)
    (hd : |d| ≤ |airyZero 1| / 2) :
    cA / 2 * (v - |airyZero 1| - d) ≤ (airyWindowProd 1 (airyZero 1 - d) u e ((-v : ℝ) : ℂ)).re := by
  obtain ⟨pref, hW, hpref⟩ := wtip_first_pref_gen hcA hrat hder u e d v hv1 hv2 hd
  have ht := wtip_first_tail_gen (c := c) (v := v) hCs u e hH hdisp hAe hl0 hl1 hlS hv2
  have hre : 1 / 2 ≤ (airyProdTail 1 u e ((-v : ℝ) : ℂ)).re := by
    have h := Complex.abs_re_le_norm
      (airyProdTail 1 u e ((-v : ℝ) : ℂ) - 1)
    rw [Complex.sub_re, Complex.one_re] at h
    have := (abs_le.mp (h.trans ht)).1
    linarith only [this]
  have hnn : 0 ≤ v - |airyZero 1| - d := by linarith only [hv1]
  have hp0 : 0 ≤ pref := le_trans (mul_nonneg hcA.le hnn) hpref
  rw [hW, Complex.re_ofReal_mul]
  nlinarith only [mul_le_mul_of_nonneg_left hre hp0, hpref]

/-- The Virasoro form of `wtip_first_ge_gen`: `Re W(-v) ≥ (c_A/2)(v - |a_1| - d)` on cell 1. -/
theorem wtip_first_ge {cA : ℝ} (hcA : 0 < cA)
    (hrat : ∀ v : ℝ, |airyZero 1| / 2 ≤ v → v ≤ (|airyZero 1| + |airyZero 2|) / 2 →
      cA * (v - |airyZero 1|) ^ 2 ≤ airyAi (-v) ^ 2)
    (hder : cA ≤ airyAi' (airyZero 1) ^ 2) {P : UpperParams} {c d v Cs : ℝ} (hCs : 0 ≤ Cs)
    (hdisp : ∀ k : ℕ, 2 ≤ k →
      |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hAe : ∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) (hl0 : 0 ≤ lam c) (hl1 : lam c ≤ 1)
    (hlS : Gc Cs * lam c * Zsum ≤ 1 / 4)
    (hv1 : |airyZero 1| + d ≤ v) (hv2 : v ≤ (|airyZero 1| + |airyZero 2|) / 2)
    (hd : |d| ≤ |airyZero 1| / 2) :
    cA / 2 * (v - |airyZero 1| - d) ≤ (Wtip P c d ((-v : ℝ) : ℂ)).re :=
  wtip_first_ge_gen hcA hrat hder (uSite P.toCutoffParams c) (epsU P c) (wtip_tail_hyp P c) hCs hdisp hAe
    hl0 hl1 hlS hv1 hv2 hd

/-- General-`D` form of `wtip_first_ge`: `Re W_D^{tip}(-v) ≥ (c_A/2)(v - |a_1| - d)` on cell 1. -/
theorem wtip_first_geOf (D : OuterStrip.UpperDatum) {cA : ℝ} (hcA : 0 < cA)
    (hrat : ∀ v : ℝ, |airyZero 1| / 2 ≤ v → v ≤ (|airyZero 1| + |airyZero 2|) / 2 →
      cA * (v - |airyZero 1|) ^ 2 ≤ airyAi (-v) ^ 2)
    (hder : cA ≤ airyAi' (airyZero 1) ^ 2) {P : UpperParams} {c d v Cs : ℝ} (hCs : 0 ≤ Cs)
    (hdisp : ∀ k : ℕ, 2 ≤ k →
      |airyZero k - uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hAe : ∀ k : ℕ, 2 ≤ k → epsUOf D P c k ^ 2 ≤ Cs * lam c) (hl0 : 0 ≤ lam c) (hl1 : lam c ≤ 1)
    (hlS : Gc Cs * lam c * Zsum ≤ 1 / 4)
    (hv1 : |airyZero 1| + d ≤ v) (hv2 : v ≤ (|airyZero 1| + |airyZero 2|) / 2)
    (hd : |d| ≤ |airyZero 1| / 2) :
    cA / 2 * (v - |airyZero 1| - d) ≤ (WtipOf D P c d ((-v : ℝ) : ℂ)).re :=
  wtip_first_ge_gen hcA hrat hder _ _ (wtip_tail_hypOf D P c) hCs hdisp hAe hl0 hl1 hlS hv1 hv2 hd

/-- `c^{-4/3} log c · D ≤ ε` for `c` large. -/
lemma d_small {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → D * c ^ (-(4 / 3) : ℝ) * Real.log c ≤ ε := by
  obtain ⟨c0, hc0, h⟩ := ell_le_eps (show 0 < ε / D by positivity)
  refine ⟨c0, hc0, fun c hc => ?_⟩
  have hc1 : 1 ≤ c := hc0.trans hc
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc1
  have h1 : c ^ (-(4 / 3) : ℝ) ≤ c ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  calc D * c ^ (-(4 / 3) : ℝ) * Real.log c ≤ D * c ^ (-1 : ℝ) * Real.log c := by gcongr
    _ = D * (c ^ (-1 : ℝ) * Real.log c) := by ring
    _ ≤ D * (ε / D) := by gcongr; exact h c hc
    _ = ε := by field_simp

/-- **`E8cellFirst` over `D`**: the slope floor on cell 1, with the window `W_D^{tip}` (`WtipOf D`). -/
def E8cellFirstOf (D : OuterStrip.UpperDatum) (_rs C _C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  ∀ v : ℝ, |airyZero 1| + d ≤ v → v ≤ (|airyZero 1| + |airyZero 2|) / 2 →
    C⁻¹ * (v - |airyZero 1| - d) ≤ (WtipOf D P c d ((-v : ℝ) : ℂ)).re

/-- The general-`D` slope floor on cell 1, from `wtip_first_geOf`. -/
theorem e8cellFirstOf (D : OuterStrip.UpperDatum) : UniformEstBuf (E8cellFirstOf D) := by
  obtain ⟨cA, hcA, hrat, hder⟩ := airy_ratio_lower
  obtain ⟨r0, hr0, hS3⟩ := site_data3Of D
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hP⟩ := hS3 rs hrs hrs'
  refine ⟨R, hR, fun P0 hP0 => ?_⟩
  obtain ⟨Cs, hCs, hPs⟩ := hP P0 hP0
  have hCs0 : 0 ≤ Cs := by linarith only [hCs]
  refine ⟨max 1 (2 / cA), le_max_left _ _, fun P hP hPR => ⟨0, le_rfl, fun Dr hDr => ?_⟩⟩
  obtain ⟨c0, hc0⟩ := hPs P hP hPR Dr hDr
  have hG := Gc_nonneg hCs0
  have hZ := Zsum_nonneg
  have hgz : 0 ≤ Gc Cs * Zsum := mul_nonneg hG hZ
  obtain ⟨cl, hcl1, hl⟩ := UpperE1.lam_le_of_large
    (show 0 < min 1 (1 / (4 * (Gc Cs * Zsum + 1))) from lt_min one_pos (by positivity))
  have ha1 : 0 < |airyZero 1| / 2 := by
    have := abs_pos.2 (airyZero_neg 1).ne; positivity
  obtain ⟨cd, hcd1, hdd⟩ := d_small hDr ha1
  refine ⟨max (max c0 cl) cd, fun c hc d hd => ?_⟩
  have hc0' : c0 ≤ c := (le_max_left _ _).trans (le_max_left _ _) |>.trans hc
  have hcl' : cl ≤ c := (le_max_right _ _).trans (le_max_left _ _) |>.trans hc
  have hcd' : cd ≤ c := (le_max_right _ _).trans hc
  obtain ⟨hdisp, hAe, -⟩ := hc0 c hc0' d hd
  have hlc := hl c hcl'
  have hlam0 : 0 ≤ lam c := by
    have : 0 < c := by linarith only [hcl1, hcl']
    exact (UpperE8.lam_pos' this).le
  have hl1 : lam c ≤ 1 := hlc.trans (min_le_left _ _)
  have hlS : Gc Cs * lam c * Zsum ≤ 1 / 4 := by
    have h2 : lam c ≤ 1 / (4 * (Gc Cs * Zsum + 1)) := hlc.trans (min_le_right _ _)
    have h3 : lam c * (4 * (Gc Cs * Zsum + 1)) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at h2
    have : Gc Cs * lam c * Zsum = lam c * (Gc Cs * Zsum) := by ring
    rw [this]
    nlinarith only [h3, hlam0, hgz]
  have hdabs : |d| ≤ |airyZero 1| / 2 := hd.trans (hdd c hcd')
  intro v hv1 hv2
  have hge := wtip_first_geOf D hcA hrat hder hCs0 hdisp hAe hlam0 hl1 hlS hv1 hv2 hdabs
  have hnn : 0 ≤ v - |airyZero 1| - d := by linarith only [hv1]
  have hC : (max 1 (2 / cA))⁻¹ ≤ cA / 2 := by
    have := inv_anti₀ (show 0 < 2 / cA by positivity) (le_max_right 1 (2 / cA))
    rwa [inv_div] at this
  exact (mul_le_mul_of_nonneg_right hC hnn).trans hge

/-- **`E8cellFirst`**: the Virasoro slope floor on cell 1, the Virasoro instance of `e8cellFirstOf`
(for `c` large the Virasoro window agrees with `WtipOf virasoroUpperDatum`, `wtipOf_virasoro_eventually`). -/
theorem e8cellFirst : UniformEstBuf E8cellFirst := by
  obtain ⟨r0, hr0, hS⟩ := e8cellFirstOf OuterStrip.virasoroUpperDatum
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨{ R with ν0max := min R.ν0max (kTip / 10) }, lt_min hR (by positivity), fun P0 hP0 => ?_⟩
  have hok0 : R.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hRP P0 hok0
  obtain ⟨cv, -, hvir⟩ := wtipOf_virasoro_eventually P0 hν
  refine ⟨C, hC, fun P hPP hRok => ?_⟩
  obtain ⟨C', hC', hD⟩ := hP P hPP ⟨hPP ▸ hok0, hRok.2.1, hRok.2.2⟩
  refine ⟨C', hC', fun Dr hDr => ?_⟩
  obtain ⟨c0', hc0'⟩ := hD Dr hDr
  refine ⟨max c0' cv, fun c hc d hd => ?_⟩
  have hW := (hvir c ((le_max_right _ _).trans hc)).2.2.1 P hPP d
  have h := hc0' c ((le_max_left _ _).trans hc) d hd
  unfold E8cellFirstOf at h
  unfold E8cellFirst
  simp only [hW] at h
  exact h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4First.e8cellFirstOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cellFirstOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4First.wtip_first_geOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_first_geOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4First.e8cellFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cellFirst

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4First
