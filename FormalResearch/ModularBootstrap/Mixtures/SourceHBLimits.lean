module

public import FormalResearch.ModularBootstrap.Mixtures.SourceHBLower
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBMain
public import FormalResearch.ModularBootstrap.Mixtures.DualityLP

/-!
# `gt:hb`(2): the infinite-order LP limit and the bounded-offset lower bound for `B_n` (`CommonSource`)

Two clauses of Theorem HB (`gt:hb`, `virasoro_two_level.tex`) part (2) that follow from the constrained duality
and the lower bound `ftlfw_hb_commonSource` but were not stated for the maximal terminal threshold
`B(c) = F.B C c` of prescribed sites:

* `src_hb_lp_limit` (`ds:LP`(ii) at the prescribed sites): for all large `c` the infinite-order constrained derivative
  limit `T_F^{[∞]} = inf_N T_F^{[N]}` (`thrInfS`, over the odd Laguerre spans) equals `B(c)`, and `T_F^{[N]} → B(c)`.
  Proof: a crossing measure on `F ∪ [B, ∞)` (`src_hb_attained`) bounds every `T_F^{[N]}` below by `B`
  (`not_oddFeasibleS_of_crossingMeasure`); for `τ > B` there is no crossing measure on `F ∪ [τ, ∞)`, so by
  `ds:LP`(i) (`ds_LP_i_src`) a finite odd test is feasible on `F ∪ [τ, ∞)`.
* `src_hb_lower_bdd` (the bounded-offset lower side of `(gt:hb-thresh)`, `wone:ftlfw`): for prescribed offsets bounded
  by `R_off` there is `D_-(R_off)` with `B(c) ≥ ξ̄ c - c_* t_m c^{1/3} - D_-`.  Proof: a feasible test above `B`
  (`src_hb_attained`) is weakly feasible and nonnegative at the sites, so `ftlfw_hb_commonSource` bounds its threshold.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.LP

/-- A crossing measure on `F ∪ [τ, ∞)` bounds every finite-order threshold `T_F^{[N]}` below by `τ`. -/
private lemma ofReal_le_thrNS_of_crossingMeasure {src : ShiftSource} {a : ℝ}
    (hnnV : ∀ t : ℝ, 0 ≤ t → 0 ≤ src.cardyV a t) (meas : SourceCrossingMeasure src a) {F : Set ℝ} {τ : ℝ}
    (hν : meas.ν (F ∪ Ici τ)ᶜ = 0) (N : ℕ) : ENNReal.ofReal τ ≤ thrNS src a F N := by
  refine le_iInf fun T => le_iInf fun ⟨hT, p, hp⟩ => ?_
  by_contra hlt
  have hτ : T < τ := ((ENNReal.ofReal_lt_ofReal_iff' |>.1 (not_le.1 hlt))).1
  have hsub : (F ∪ Ici τ) ⊆ F ∪ Ici T := union_subset_union_right F (Ici_subset_Ici.2 hτ.le)
  exact not_oddFeasibleS_of_crossingMeasure hnnV meas hν N p ⟨hp.1, fun t ht => hp.2.1 t (hsub ht), hp.2.2⟩

/-- **`gt:hb`(2), `ds:LP` at the prescribed sites** (`CommonSource`, strict Hermite-Biehler datum `D`, any prescribed
sites `F`): for all large `c` the infinite-order constrained derivative LP limit `T_F^{[∞]} = inf_N T_F^{[N]}` equals the
maximal terminal threshold `B(c)`, and `T_F^{[N]} → B(c)` as the order `N → ∞`. -/
theorem src_hb_lp_limit (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop,
      thrInfS C.src (c / 12) (hbSiteSet D (F.s c)) = ENNReal.ofReal (F.B C c) ∧
      Tendsto (fun N : ℕ => thrNS C.src (c / 12) (hbSiteSet D (F.s c)) N) atTop
        (𝓝 (ENNReal.ofReal (F.B C c))) := by
  filter_upwards [src_hb_attained C D F, F.eventually_pos, eventually_ge_atTop (12 * C.a₀)]
    with c hatt hpos hc
  obtain ⟨hB, ⟨meas, hmeas⟩, hgr, -⟩ := hatt
  have hAt : C.F.At (c / 12) := C.at_ (by linarith)
  have hnnV : ∀ t : ℝ, 0 ≤ t → 0 ≤ C.src.cardyV (c / 12) t := fun t ht => hAt.nonneg_V ht
  set X : Set ℝ := hbSiteSet D (F.s c) with hX
  have hXc : IsCompact X := (hbSiteSet_finite D (F.s c)).isCompact
  have hXpos : X ⊆ Ioi 0 := by
    rintro t ⟨z, hz, rfl⟩
    exact hpos z hz.1 hz.2
  obtain ⟨m, hm0, hXm⟩ := exists_pos_lower_bound hXc hXpos
  have hge : ∀ N : ℕ, ENNReal.ofReal (F.B C c) ≤ thrNS C.src (c / 12) X N := fun N =>
    ofReal_le_thrNS_of_crossingMeasure hnnV meas hmeas N
  have hle : thrInfS C.src (c / 12) X ≤ ENNReal.ofReal (F.B C c) := by
    by_contra hlt
    obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
    have hBr : F.B C c < r := (ENNReal.ofReal_lt_ofReal_iff'.1 hr1).1
    have hnone := (hgr r hBr).1
    have hXr : IsClosed (X ∪ Ici r) := hXc.isClosed.union isClosed_Ici
    have hsub : X ∪ Ici r ⊆ Ici (min m r) := fun t ht => by
      rcases ht with ht | ht
      · exact le_trans (min_le_left _ _) (hXm ht)
      · exact le_trans (min_le_right _ _) ht
    have hnotex : ¬ ∃ meas : SourceCrossingMeasure C.src (c / 12), meas.ν (X ∪ Ici r)ᶜ = 0 := by
      rintro ⟨meas', h'⟩
      exact hnone meas' h'
    have hT0 : 0 < min m r := lt_min hm0 (hB.trans hBr)
    have hfe : ¬ (∀ N p, ¬ OddFeasibleS C.src (c / 12) N (X ∪ Ici r) p) :=
      fun h => hnotex ((ds_LP_i_src hnnV hT0 hXr hsub).1 h)
    push Not at hfe
    obtain ⟨N, p, hp⟩ := hfe
    have h1 : thrNS C.src (c / 12) X N ≤ ENNReal.ofReal r :=
      iInf₂_le r ⟨hB.trans hBr, p, hp⟩
    have h2 : thrInfS C.src (c / 12) X ≤ ENNReal.ofReal r := (iInf_le _ N).trans h1
    exact absurd (lt_of_lt_of_le hr2 h2) (lt_irrefl _)
  have hinf : thrInfS C.src (c / 12) X = ENNReal.ofReal (F.B C c) :=
    le_antisymm hle (le_iInf hge)
  refine ⟨hinf, ?_⟩
  have := tendsto_atTop_iInf (thrNS_antitone C.src (c / 12) X)
  rwa [← show thrInfS C.src (c / 12) X = ⨅ N, thrNS C.src (c / 12) X N from rfl, hinf] at this

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_hb_lp_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_hb_lp_limit

/-- A strictly feasible test is weakly feasible when it is nonnegative on `[τ, ∞)`. -/
lemma isWeaklyFeasible_of_isFeasibleOn (src : ShiftSource) {a τ : ℝ} {X : Set ℝ} {g : ℝ → ℝ}
    (hg : src.IsFeasibleOn a (X ∪ Ici τ) g) : src.IsWeaklyFeasible a τ g := by
  obtain ⟨htc, hvac, hnn⟩ := hg
  refine ⟨htc, ?_, hvac.le, fun t ht => hnn t (Or.inr ht)⟩
  by_contra hall
  push Not at hall
  have h0 : ∫ t in Ioi (0 : ℝ), g t * src.cardyV a t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht => by simp [hall t (le_of_lt ht)]
  have : src.gVac a g = 0 := by unfold ShiftSource.gVac; rw [h0]; ring
  exact absurd hvac (by rw [this]; exact lt_irrefl _)

/-- **`gt:hb`(2), bounded-offset lower bound** (`(gt:hb-thresh)`, `wone:ftlfw`; `CommonSource`, strict Hermite-Biehler
datum `D`): for `R_off ≥ 0` there is `D_-` such that for every family of prescribed sites `F` whose offsets satisfy
`|s_{c,z} - (ξ̄ c - c_* z c^{1/3})| ≤ R_off` for all large `c`, `B(c) ≥ ξ̄ c - c_* t_m c^{1/3} - D_-` for all large `c`.
(`D_-` depends on `C`, `D` and `R_off` only; no `O(1)` upper remainder is claimed for `m_0 ≥ 2`.) -/
theorem src_hb_lower_bdd (C : CommonSource) (D : ShellHBData) {R_off : ℝ} (hR : 0 ≤ R_off) :
    ∃ D_minus : ℝ, ∀ F : HBSiteFamily D,
      (∀ᶠ c : ℝ in atTop, ∀ z ∈ D.S, z ≠ D.tm → |F.s c z - levelTime (-cStar * z) c| ≤ R_off) →
      ∀ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm) c - D_minus ≤ F.B C c := by
  obtain ⟨C₁, D₁, hft⟩ := ftlfw_hb_commonSource C D hR
  refine ⟨D₁, fun F hoff => ?_⟩
  filter_upwards [hoff, src_hb_attained C D F, eventually_ge_atTop C₁] with c hoffc hatt hc
  obtain ⟨hB, -, hgr, -⟩ := hatt
  by_contra hlt
  push Not at hlt
  set τ : ℝ := (F.B C c + (levelTime (-cStar * D.tm) c - D₁)) / 2 with hτ
  have hBτ : F.B C c < τ := by rw [hτ]; linarith
  have hτL : τ < levelTime (-cStar * D.tm) c - D₁ := by rw [hτ]; linarith
  obtain ⟨g, hg⟩ := (hgr τ hBτ).2
  have hweak := isWeaklyFeasible_of_isFeasibleOn C.src hg
  have h := hft c hc τ g (fun z => F.s c z) (fun z hz => by
      have hz' := Finset.mem_erase.1 hz
      refine ⟨?_, hg.2.2 _ (Or.inl ⟨z, ⟨hz'.2, hz'.1⟩, rfl⟩)⟩
      have := hoffc z hz'.2 hz'.1
      have e : levelTime (-cStar * z) c = xiBar * c - cStar * c ^ (1 / 3 : ℝ) * z := by
        unfold levelTime; ring
      rwa [e] at this) hweak
  have e2 : xiBar * c + cStar * |D.tm| * c ^ (1 / 3 : ℝ) = levelTime (-cStar * D.tm) c := by
    have : D.tm < 0 := lt_of_le_of_lt D.tm_le_airyZero_one (airyZero_neg 1)
    unfold levelTime
    rw [abs_of_neg this]; ring
  rw [e2] at h
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_hb_lower_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_hb_lower_bdd

end FormalResearch.ModularBootstrap.Mixtures
