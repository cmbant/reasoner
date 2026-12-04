module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CellR
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Pos
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell

/-!
# FIVE-U assembly A4: the window product at a point of a cell (`wtip_pt_factor`)

The point analogue of `pi0_split`/`pi0_factor` (`UpperE8C5Alg`, `UpperE8C5CellR`), through the generic branch of `airyWindowProd`
(`airyWindowProd_eq_of_ne`): for `v` off the Airy zeros,
`Re W_D^tip(-v; d) = Ai(-v)² (v - |a_1| - d)/(v - |a_1|)² · (∏_{2 ≤ k ≤ L} (1 + ε_k²/(-v - a_k)²)) (1 + R)`, `|R| ≤ exp S - 1`,
where `S` bounds the displacement sum `∑_k 2|δ_k|/|x - a_k| + δ_k²/(x - a_k)²` (`δ_k = a_k - u_k`, `x = -v`; `defectPt`).
`defectPt_le_node`: in a Voronoi cell of `a_n` (`AiryCell`), with `u_n = a_n`, the point displacement sum is `≤ 4×` the node sum
`defectTerm` of `UpperE8C5Defect`, so `defect_sum_le` bounds it.  Both `E8cellLow` and `E8cellMid` read off the same factorisation:
the comb `∏ (1 + ε_k²/(x - a_k)²)` is `≥ 1`, and `Euler` (`UpperA4Euler`) evaluates it for the cell.
Class: proved.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4Wpt

open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.Special UpperE8 UpperDesign

/-- The displacement term of the factor `k` at a point `x` (zero unless `2 ≤ k`). -/
noncomputable def defectPt (u : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  if 2 ≤ k then 2 * |airyZero k - u k| / |x - airyZero k| + (airyZero k - u k) ^ 2 / (x - airyZero k) ^ 2 else 0

lemma defectPt_nonneg (u : ℕ → ℝ) (x : ℝ) (k : ℕ) : 0 ≤ defectPt u x k := by
  unfold defectPt; split_ifs
  · positivity
  · exact le_rfl

/-- **Multiplicative splitting of the Airy tail at a point** (the generic-branch analogue of `tail_split`). -/
lemma tail_split_pt {u e : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u e) {x : ℝ}
    (hx : ∀ k : ℕ, 2 ≤ k → x ≠ airyZero k) {L : ℕ} (hL : ∀ k : ℕ, L < k → e k = 0) {S : ℝ}
    (hsum : Summable (defectPt u x)) (hS : ∑' k, defectPt u x k ≤ S) :
    ∃ T R : ℝ, airyProdTail 1 u e (x : ℂ) = (T : ℂ) ∧ 0 ≤ T ∧
      T = (∏ k ∈ Finset.Icc 2 L, (1 + e k ^ 2 / (x - airyZero k) ^ 2)) * (1 + R) ∧ |R| ≤ Real.exp S - 1 := by
  have hP := hasProd_airyProdTail hH (u := (x : ℂ))
    (fun k hk h => hx k (by omega) (Complex.ofReal_injective h))
  set p : ℕ → ℝ := fun m => ((x - u (1 + 1 + m)) ^ 2 + e (1 + 1 + m) ^ 2) / (x - airyZero (1 + 1 + m)) ^ 2 with hp
  have hfun : (fun m : ℕ => airyProdFactor u e (1 + 1 + m) (x : ℂ)) = fun m => ((p m : ℝ) : ℂ) := by
    funext m; rw [airyProdFactor_ofReal]
  rw [hfun] at hP
  have hp0 : ∀ m, 0 ≤ p m := fun m => by simp only [hp]; positivity
  obtain ⟨T, hT0, hT⟩ := hasProd_real_nonneg hp0 hP
  rw [hT] at hP
  have htend : Tendsto (fun s : Finset ℕ => ∏ b ∈ s, p b) atTop (𝓝 T) := by
    have h1 := (Complex.continuous_re.tendsto _).comp hP
    have e1 : ∀ s : Finset ℕ, (∏ b ∈ s, ((p b : ℝ) : ℂ)) = ((∏ b ∈ s, p b : ℝ) : ℂ) := fun s => by
      push_cast; rfl
    simp only [Function.comp_def, e1, Complex.ofReal_re] at h1
    exact h1
  have hxk : ∀ m : ℕ, x - airyZero (1 + 1 + m) ≠ 0 := fun m => sub_ne_zero.2 (hx _ (by omega))
  set cm : ℕ → ℝ := fun m => 1 + e (1 + 1 + m) ^ 2 / (x - airyZero (1 + 1 + m)) ^ 2 with hcm
  have hcm1 : ∀ m, 1 ≤ cm m := fun m => by
    have : 0 ≤ e (1 + 1 + m) ^ 2 / (x - airyZero (1 + 1 + m)) ^ 2 := by positivity
    simp only [hcm]; linarith
  have hcm0 : ∀ m, 0 < cm m := fun m => lt_of_lt_of_le one_pos (hcm1 m)
  set Tc : ℝ := ∏ m ∈ Finset.range (L - 1), cm m with hTc
  have hTc1 : 1 ≤ Tc := by
    have : ∏ m ∈ Finset.range (L - 1), (1 : ℝ) ≤ Tc :=
      Finset.prod_le_prod₀ (f := fun _ => (1 : ℝ)) (g := cm) (fun _ _ => zero_le_one) fun m _ => hcm1 m
    simpa using this
  have hTc0 : 0 < Tc := lt_of_lt_of_le one_pos hTc1
  have hcm_out : ∀ m, L - 1 ≤ m → cm m = 1 := fun m hm => by
    have : e (1 + 1 + m) = 0 := hL _ (by omega)
    simp only [hcm, this]; simp
  set q : ℕ → ℝ := fun m => p m / cm m with hq
  have hqd : ∀ m, |q m - 1| ≤ defectPt u x (1 + 1 + m) := by
    intro m
    have hxm := hxk m
    have hx2 : 0 < (x - airyZero (1 + 1 + m)) ^ 2 := by positivity
    have hqe : q m = (((x - airyZero (1 + 1 + m)) + (airyZero (1 + 1 + m) - u (1 + 1 + m))) ^ 2 +
        e (1 + 1 + m) ^ 2) / ((x - airyZero (1 + 1 + m)) ^ 2 + e (1 + 1 + m) ^ 2) := by
      simp only [hq, hp, hcm]
      have : (x - airyZero (1 + 1 + m)) + (airyZero (1 + 1 + m) - u (1 + 1 + m)) = x - u (1 + 1 + m) := by ring
      rw [this]
      field_simp
    have hdt : defectPt u x (1 + 1 + m) =
        2 * |airyZero (1 + 1 + m) - u (1 + 1 + m)| / |x - airyZero (1 + 1 + m)| +
          (airyZero (1 + 1 + m) - u (1 + 1 + m)) ^ 2 / (x - airyZero (1 + 1 + m)) ^ 2 := by
      unfold defectPt
      simp only [show 2 ≤ 1 + 1 + m by omega, ↓reduceIte]
    rw [hqe, hdt]
    exact factor_ratio_sub_one hxm
  have hev : ∀ᶠ s : Finset ℕ in atTop, Finset.range (L - 1) ⊆ s := eventually_ge_atTop _
  have hprod : ∀ s : Finset ℕ, Finset.range (L - 1) ⊆ s → ∏ b ∈ s, p b = Tc * ∏ b ∈ s, q b := by
    intro s hs
    have h1 : ∏ b ∈ s, cm b = Tc := by
      rw [hTc]
      refine (Finset.prod_subset hs fun m _ hm => hcm_out m ?_).symm
      simpa using hm
    rw [← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp only [hq]; field_simp [(hcm0 m).ne']
  have hbound : ∀ s : Finset ℕ, |∏ b ∈ s, q b - 1| ≤ Real.exp S - 1 := by
    intro s
    have h := norm_prod_sub_one_le s (fun m => ((q m - 1 : ℝ) : ℂ))
    have e1 : (∏ i ∈ s, (1 + ((q i - 1 : ℝ) : ℂ))) = ((∏ i ∈ s, q i : ℝ) : ℂ) := by
      push_cast; refine Finset.prod_congr rfl fun i _ => ?_; ring
    rw [e1, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    refine h.trans ?_
    have hsm : ∑ i ∈ s, ‖((q i - 1 : ℝ) : ℂ)‖ ≤ S := by
      calc ∑ i ∈ s, ‖((q i - 1 : ℝ) : ℂ)‖ ≤ ∑ i ∈ s, defectPt u x (1 + 1 + i) :=
            Finset.sum_le_sum fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hqd i
        _ = ∑ k ∈ s.map ⟨fun i => 1 + 1 + i, fun a b h => by simpa using h⟩, defectPt u x k := by
            rw [Finset.sum_map]; rfl
        _ ≤ ∑' k, defectPt u x k := hsum.sum_le_tsum _ fun k _ => defectPt_nonneg _ _ _
        _ ≤ S := hS
    linarith [Real.exp_le_exp.mpr hsm]
  have hq_t : Tendsto (fun s : Finset ℕ => ∏ b ∈ s, q b) atTop (𝓝 (T / Tc)) := by
    have h1 := htend.div_const Tc
    refine h1.congr' ?_
    filter_upwards [hev] with s hs
    rw [hprod s hs]; field_simp
  have hlim : |T / Tc - 1| ≤ Real.exp S - 1 := by
    have ht : Tendsto (fun s : Finset ℕ => |∏ b ∈ s, q b - 1|) atTop (𝓝 |T / Tc - 1|) :=
      ((continuous_abs.comp (continuous_id.sub continuous_const)).tendsto _).comp hq_t
    exact le_of_tendsto' ht hbound
  refine ⟨T, T / Tc - 1, hT, hT0, ?_, by simpa using hlim⟩
  have hTc' : Tc = ∏ k ∈ Finset.Icc 2 L, (1 + e k ^ 2 / (x - airyZero k) ^ 2) := by
    have h1 : Tc = ∏ k ∈ Finset.Ico 2 (L + 1), (1 + e k ^ 2 / (x - airyZero k) ^ 2) := by
      rw [hTc, Finset.prod_Ico_eq_prod_range]
      have : L + 1 - 2 = L - 1 := by omega
      rw [this]
    have h2 : Finset.Ico 2 (L + 1) = Finset.Icc 2 L := by
      ext; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [h1, h2]
  rw [← hTc']
  field_simp
  ring

/-- **`wtip_pt_factor`: `Re W_D^tip` at a point `-v` off the Airy zeros** (the generic branch of `airyWindowProd`):
`Re W(-v) = Ai(-v)² (v - |a_1| - d)/(v - |a_1|)² · T`, `T = (∏_{2 ≤ k ≤ L} (1 + ε_k²/(-v - a_k)²)) (1 + R) ≥ 0`, `|R| ≤ exp S - 1`,
for any `S` bounding the displacement sum `defectPt` (`ε_k = 0` for `k > L`).  `L = 2 N_split` works for `epsU`. -/
theorem wtip_pt_factor_gen (u w : ℕ → ℝ) (hH : AiryProdTailHypothesis 1 u w) (d : ℝ) {v : ℝ}
    (hv : ∀ k : ℕ, 1 ≤ k → -v ≠ airyZero k) {L : ℕ}
    (hL : ∀ k : ℕ, L < k → w k = 0) {S : ℝ}
    (hsum : Summable (defectPt u (-v)))
    (hS : ∑' k, defectPt u (-v) k ≤ S) :
    ∃ R : ℝ, (airyWindowProd 1 (airyZero 1 - d) u w ((-v : ℝ) : ℂ)).re =
        airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) *
          ((∏ k ∈ Finset.Icc 2 L, (1 + w k ^ 2 / (-v - airyZero k) ^ 2)) * (1 + R)) ∧
      |R| ≤ Real.exp S - 1 ∧ 0 ≤ (∏ k ∈ Finset.Icc 2 L, (1 + w k ^ 2 / (-v - airyZero k) ^ 2)) * (1 + R) := by
  obtain ⟨T, R, hT, hT0, hTe, hR⟩ := tail_split_pt hH (x := -v) (fun k hk => hv k (by omega)) hL hsum hS
  refine ⟨R, ?_, hR, hTe ▸ hT0⟩
  have hu : ∀ n : ℕ, 1 ≤ n → (((-v : ℝ)) : ℂ) ≠ (airyZero n : ℂ) := fun n hn h =>
    hv n hn (Complex.ofReal_injective h)
  rw [airyWindowProd_eq_of_ne 1 (airyZero 1 - d) _ _ hu, hT, ← hTe]
  have ha1 : |airyZero 1| = -airyZero 1 := abs_of_neg (airyZero_neg 1)
  have hne : v + airyZero 1 ≠ 0 := fun h => hv 1 le_rfl (by linarith)
  have e : -airyAiC ((-v : ℝ) : ℂ) ^ 2 * (((-v : ℝ) : ℂ) - ((airyZero 1 - d : ℝ) : ℂ)) /
      (∏ k ∈ Finset.Icc 1 1, (((-v : ℝ) : ℂ) - (airyZero k : ℂ)) ^ 2) * (T : ℂ) =
      ((airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) * T : ℝ) : ℂ) := by
    rw [airyAiC_ofReal]
    simp only [Finset.Icc_self, Finset.prod_singleton]
    rw [ha1, sub_neg_eq_add]
    have hne' : (v : ℂ) + (airyZero 1 : ℂ) ≠ 0 := by exact_mod_cast hne
    have hne3 : -(v : ℂ) - (airyZero 1 : ℂ) ≠ 0 := by
      intro h; apply hne'; linear_combination -h
    push_cast
    field_simp
    ring
  rw [e, Complex.ofReal_re]

/-- The Virasoro form of `wtip_pt_factor_gen` (`Re W(-v) = ...` at `Wtip`). -/
theorem wtip_pt_factor (P : UpperParams) (c d : ℝ) {v : ℝ} (hv : ∀ k : ℕ, 1 ≤ k → -v ≠ airyZero k) {L : ℕ}
    (hL : ∀ k : ℕ, L < k → epsU P c k = 0) {S : ℝ}
    (hsum : Summable (defectPt (uSite P.toCutoffParams c) (-v)))
    (hS : ∑' k, defectPt (uSite P.toCutoffParams c) (-v) k ≤ S) :
    ∃ R : ℝ, (Wtip P c d ((-v : ℝ) : ℂ)).re =
        airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) *
          ((∏ k ∈ Finset.Icc 2 L, (1 + epsU P c k ^ 2 / (-v - airyZero k) ^ 2)) * (1 + R)) ∧
      |R| ≤ Real.exp S - 1 ∧ 0 ≤ (∏ k ∈ Finset.Icc 2 L, (1 + epsU P c k ^ 2 / (-v - airyZero k) ^ 2)) * (1 + R) :=
  wtip_pt_factor_gen (uSite P.toCutoffParams c) (epsU P c) (wtip_tail_hyp P c) d hv hL hsum hS

/-- The general-`D` form of `wtip_pt_factor` (`WtipOf D`, `uSiteOf D`, `epsUOf D`). -/
theorem wtip_pt_factorOf (D : OuterStrip.UpperDatum) (P : UpperParams) (c d : ℝ) {v : ℝ}
    (hv : ∀ k : ℕ, 1 ≤ k → -v ≠ airyZero k) {L : ℕ}
    (hL : ∀ k : ℕ, L < k → epsUOf D P c k = 0) {S : ℝ}
    (hsum : Summable (defectPt (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (-v)))
    (hS : ∑' k, defectPt (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (-v) k ≤ S) :
    ∃ R : ℝ, (WtipOf D P c d ((-v : ℝ) : ℂ)).re =
        airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) *
          ((∏ k ∈ Finset.Icc 2 L, (1 + epsUOf D P c k ^ 2 / (-v - airyZero k) ^ 2)) * (1 + R)) ∧
      |R| ≤ Real.exp S - 1 ∧ 0 ≤ (∏ k ∈ Finset.Icc 2 L, (1 + epsUOf D P c k ^ 2 / (-v - airyZero k) ^ 2)) * (1 + R) :=
  wtip_pt_factor_gen _ _ (wtip_tail_hypOf D P c) d hv hL hsum hS

/-- The Voronoi cell: `|a_n - a_k| ≤ 2 |x - a_k|` for `x = -v`, `v` in the cell of `a_n`, `k ≠ n`. -/
lemma cell_half {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hc : AiryCell n v) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≠ n) :
    |airyZero n - airyZero k| ≤ 2 * |-v - airyZero k| := by
  obtain ⟨h1, h2⟩ := hc
  have hmono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → |airyZero i| ≤ |airyZero j| := fun i j hi hij => by
    rcases hij.eq_or_lt with h | h
    · rw [h]
    · have := airyZero_lt_of_lt hi h
      rw [abs_of_neg (airyZero_neg i), abs_of_neg (airyZero_neg j)]; linarith
  have eN : ∀ m : ℕ, 1 ≤ m → airyZero m = -|airyZero m| := fun m _ => by
    rw [abs_of_neg (airyZero_neg m)]; ring
  have an := eN n (by omega)
  have ak := eN k hk
  have hm1 := hmono (n - 1) n (by omega) (by omega)
  have hn1 := hmono n (n + 1) (by omega) (by omega)
  rcases lt_or_gt_of_ne hkn with hlt | hgt
  · have hk' : |airyZero k| ≤ |airyZero (n - 1)| := hmono k (n - 1) hk (by omega)
    have hlt' : |airyZero k| ≤ |airyZero n| := hmono k n hk hlt.le
    rw [abs_of_nonpos (by linarith : airyZero n - airyZero k ≤ 0),
      abs_of_nonpos (by linarith : -v - airyZero k ≤ 0)]
    linarith
  · have hk' : |airyZero (n + 1)| ≤ |airyZero k| := hmono (n + 1) k (by omega) (by omega)
    have hgt' : |airyZero n| ≤ |airyZero k| := hmono n k (by omega) hgt.le
    rw [abs_of_nonneg (by linarith : 0 ≤ airyZero n - airyZero k),
      abs_of_nonneg (by linarith : 0 ≤ -v - airyZero k)]
    linarith

/-- `defectPt ≤ 4 defectTerm` in a cell of `a_n` with `u_n = a_n`. -/
lemma defectPt_le_node {u : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n) (hu : u n = airyZero n) {v : ℝ} (hc : AiryCell n v)
    (k : ℕ) : defectPt u (-v) k ≤ 4 * defectTerm u n k := by
  unfold defectPt defectTerm
  by_cases hk : 2 ≤ k
  · by_cases hkn : k = n
    · subst hkn; simp [hk, hu]
    · have hh := cell_half hn hc (by omega) hkn
      have hne : airyZero n - airyZero k ≠ 0 := sub_ne_zero.2 (airyZero_ne_of_ne (by omega) (by omega) (Ne.symm hkn))
      have hpos : 0 < |airyZero n - airyZero k| := abs_pos.2 hne
      have hx : 0 < |-v - airyZero k| := lt_of_lt_of_le (half_pos hpos) (by linarith : |airyZero n - airyZero k| / 2 ≤ |-v - airyZero k|)
      simp only [hk, hkn, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      set δ := |airyZero k - u k|
      have h1 : 2 * δ / |-v - airyZero k| ≤ 4 * (2 * δ / |airyZero n - airyZero k|) := by
        rw [div_le_iff₀ hx]
        have : 4 * (2 * δ / |airyZero n - airyZero k|) * |-v - airyZero k| ≥
            4 * (2 * δ / |airyZero n - airyZero k|) * (|airyZero n - airyZero k| / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have e : 4 * (2 * δ / |airyZero n - airyZero k|) * (|airyZero n - airyZero k| / 2) = 4 * δ := by
          field_simp
        have hδ : 0 ≤ δ := abs_nonneg _
        nlinarith only [this, e, hδ]
      have h2 : (airyZero k - u k) ^ 2 / (-v - airyZero k) ^ 2 ≤
          4 * ((airyZero k - u k) ^ 2 / (airyZero n - airyZero k) ^ 2) := by
        have hx0 : -v - airyZero k ≠ 0 := abs_pos.1 hx
        have hx2 : 0 < (-v - airyZero k) ^ 2 := by positivity
        rw [div_le_iff₀ hx2]
        have hsq : (airyZero n - airyZero k) ^ 2 ≤ 4 * (-v - airyZero k) ^ 2 := by
          have := sq_le_sq' (by linarith [abs_nonneg (-v - airyZero k), neg_abs_le (airyZero n - airyZero k)] :
            -(2 * |-v - airyZero k|) ≤ airyZero n - airyZero k) (by linarith [le_abs_self (airyZero n - airyZero k)] :
            airyZero n - airyZero k ≤ 2 * |-v - airyZero k|)
          rw [mul_pow, sq_abs] at this
          linarith
        have hd2 : 0 < (airyZero n - airyZero k) ^ 2 := by positivity
        rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hd2]
        nlinarith only [hsq, sq_nonneg (airyZero k - u k)]
      linarith only [h1, h2]
  · simp [hk]

/-- **The point displacement sum in a cell** (`defect_sum_le` at the node, times 4): for `n ≤ N`, `v` in the cell of `a_n`,
`u_k = a_k` for `2 ≤ k ≤ N` and `|a_k - u_k| ≤ D k^{-2/3}` for `k > N`:
`defectPt` is summable with sum `≤ 4 (5 D N^{-1/3} (5 + log 2N) + 40 D²)`. -/
theorem pt_defect_le {N n : ℕ} {u : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hN : 1 ≤ N) (hn : 2 ≤ n) (hnN : n ≤ N)
    (hu0 : ∀ k : ℕ, 2 ≤ k → k ≤ N → u k = airyZero k)
    (hu : ∀ k : ℕ, N < k → |airyZero k - u k| ≤ D * (k : ℝ) ^ (-(2 / 3) : ℝ)) {v : ℝ} (hc : AiryCell n v) :
    Summable (defectPt u (-v)) ∧
      ∑' k, defectPt u (-v) k ≤ 4 * (5 * D * (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) + 40 * D ^ 2) := by
  obtain ⟨hs, hle⟩ := defect_sum_le hD hN hn (by omega) hu0 hu
  have hle' : ∀ k, defectPt u (-v) k ≤ 4 * defectTerm u n k := defectPt_le_node hn (hu0 n hn hnN) hc
  have hs4 : Summable fun k => 4 * defectTerm u n k := hs.mul_left 4
  have hsum : Summable (defectPt u (-v)) :=
    Summable.of_nonneg_of_le (defectPt_nonneg u (-v)) hle' hs4
  refine ⟨hsum, ?_⟩
  calc ∑' k, defectPt u (-v) k ≤ ∑' k, 4 * defectTerm u n k := hsum.tsum_le_tsum hle' hs4
    _ = 4 * ∑' k, defectTerm u n k := tsum_mul_left
    _ ≤ _ := by linarith only [hle]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Wpt.wtip_pt_factor_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_pt_factor_gen

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Wpt.wtip_pt_factorOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_pt_factorOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Wpt.wtip_pt_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_pt_factor

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Wpt.pt_defect_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pt_defect_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4Wpt
