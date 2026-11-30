module

public import FormalResearch.ModularBootstrap.Integrality.HBIntegerGap
public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassNearExp
public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassShrink

/-!
# Cluster-mass equivalents and exponential concentration at the integer HB nodes (`int:hb-integer`)

`integrality.tex`, Theorem INT-3HB (`int:hb-integer`), last clauses: the cluster-mass equivalents and the
exponential concentration of `int:main` hold at every fixed terminal or subsequent HB node, with `m_0` in place
of `1` and the same ranges of `α` (`α < L(ξ_*)` at the terminal node, `α < L(ξ_*)/2` at a subsequent node).

Route.  Let `ν_n` be integer-degeneracy crossing measures on `F_n ∪ [B_n^ℤ, ∞)` (the integer optimisers, or the
near-attaining integer spectra), with `B_n = F.B C c_n`, `B_n^ℤ = hbIntThreshold C D F c_n` and
`η_n := B_n - B_n^ℤ`.  By `int_hb_integer_gap`, `0 ≤ η_n ≤ exp(-L c_n + C₁ c_n^{2/3})`, so `η_n` satisfies the
rate hypotheses of the real raw-mass results with `η_n` in place of their `η_n`:
* `gt_hb_near_raw_{terminal,double}_exp_src` (cluster-mass equivalent in the fixed window `shrinkW c z_k r`);
* `gt_hb_shrinking_raw_{terminal,double}_src` (concentration in the windows of radius `exp(-α c_n)` about
  `B_n` (terminal) or the common double-zero position `t*_{k,n}` (subsequent node)).

The real-measure results apply to every crossing measure carried by `F_n ∪ [B_n - η_n, ∞)`, and an integer
spectrum with `B_n^ℤ = B_n - η_n` is such a measure, so the integer clauses are corollaries.  The hypothesis
on `ν` is the integer-spectrum hypothesis, not a weakening: the conclusion holds for every such sequence.

The sequence form is used throughout, as in the raw-mass results: `c : ℕ → ℝ` with `c n → ∞`.

**Scope.**  The fixed-window and shrinking-window statements are for the nodes `k ≥ m_0` (terminal node
`z_k = D.tm`, subsequent nodes `z_k ∉ D.S`), as in `dsl:hb-mass` (`dual_spectrum_limit.tex`).  The prescribed
sites (`z_k ∈ D.S`, `z_k ≠ D.tm`) carry atoms of integer mass, and their raw-mass equivalent is `dsl:hb-raw`,
which is not in this module.  The constant `C₁` of `int_hb_integer_gap` is existential, as in the paper.

**Inputs.**  `int_hb_integer_gap`, `int_hb_integer_optimiser`, `gt_hb_clusters_src`,
`gt_hb_near_raw_terminal_exp_src`, `gt_hb_near_raw_double_exp_src`, `gt_hb_shrinking_raw_terminal_src`,
`gt_hb_shrinking_raw_double_src`, `exp_rate_eta_tendsto`.  No new hypothesis.

Headlines: `int_hb_integer_spectra_exist`, `int_hb_integer_clusters_src` (conclusion `HBIntClusterClaim`), and its
fixed-weight form `int_hb_integer_clusters_fixedWeight` (`CommonSource.ofProblem prob`).  All statements are **proved**.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.FoldTip FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.Special FormalResearch.SignUncertainty

/-! ### Elementary rate lemmas -/

/-- `(c^{1/3})^3 = c` for `c ≥ 0`. -/
lemma cbrt_cube_eq {c : ℝ} (hc : 0 ≤ c) : (c ^ ((1 : ℝ) / 3)) ^ 3 = c := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num

/-- `c^{2/3} = (c^{1/3})^2` for `c ≥ 0`. -/
lemma rpow_two_thirds_eq {c : ℝ} (hc : 0 ≤ c) : c ^ ((2 : ℝ) / 3) = (c ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num

/-- `C c^{2/3} ≤ (λ/2) c` for large `c`, any real `C` and `λ > 0`. -/
lemma eventually_two_thirds_le (lam C : ℝ) (hlam : 0 < lam) :
    ∀ᶠ c : ℝ in atTop, C * c ^ ((2 : ℝ) / 3) ≤ (lam / 2) * c := by
  have hx : ∀ᶠ c : ℝ in atTop, 2 * |C| / lam ≤ c ^ ((1 : ℝ) / 3) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop _
  filter_upwards [hx, eventually_ge_atTop (0 : ℝ)] with c hxc hc0
  set x := c ^ ((1 : ℝ) / 3) with hxdef
  have hcx : x ^ 3 = c := cbrt_cube_eq hc0
  have h2 : c ^ ((2 : ℝ) / 3) = x ^ 2 := rpow_two_thirds_eq hc0
  rw [h2, ← hcx]
  have hC : 2 * |C| ≤ lam * x := by
    have := (div_le_iff₀ hlam).1 hxc
    linarith [mul_comm x lam]
  have hC' : C ≤ lam / 2 * x := by linarith [le_abs_self C]
  calc C * x ^ 2 ≤ (lam / 2 * x) * x ^ 2 := mul_le_mul_of_nonneg_right hC' (sq_nonneg x)
    _ = lam / 2 * x ^ 3 := by ring

/-- `γ c^{1/3} ≤ (λ/2) c` for large `c`, any real `γ` and `λ > 0`. -/
lemma eventually_cbrt_le (γ lam : ℝ) (hlam : 0 < lam) :
    ∀ᶠ c : ℝ in atTop, γ * c ^ ((1 : ℝ) / 3) ≤ (lam / 2) * c := by
  have hx : ∀ᶠ c : ℝ in atTop, max 1 (2 * |γ| / lam) ≤ c ^ ((1 : ℝ) / 3) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop _
  filter_upwards [hx, eventually_ge_atTop (0 : ℝ)] with c hxc hc0
  set x := c ^ ((1 : ℝ) / 3) with hxdef
  have hcx : x ^ 3 = c := cbrt_cube_eq hc0
  have hx0 : 0 ≤ x := by linarith [le_trans (le_max_left _ _) hxc]
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hxc
  have hxl : 2 * |γ| ≤ lam * x := by
    have := (div_le_iff₀ hlam).1 (le_trans (le_max_right _ _) hxc)
    linarith [mul_comm x lam]
  have hγ : γ ≤ lam / 2 * x := by linarith [le_abs_self γ]
  rw [← hcx]
  calc γ * x ≤ lam / 2 * x * x := mul_le_mul_of_nonneg_right hγ hx0
    _ = lam / 2 * (x * x) := by ring
    _ ≤ lam / 2 * x ^ 3 := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx1)])
        (by linarith)

/-- Sequence form of the gap rate: `0 ≤ η_n ≤ exp(-L c_n + C₁ c_n^{2/3})` gives `η_n ≤ exp(-γ c_n^{1/3})`
for every real `γ`. -/
lemma eta_le_exp_cbrt {c η : ℕ → ℝ} {C₁ : ℝ} (hc : Tendsto c atTop atTop)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-intL * c n + C₁ * c n ^ ((2 : ℝ) / 3)))
    (γ : ℝ) :
    ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)) := by
  have hA := hc.eventually (eventually_two_thirds_le intL C₁ intL_pos)
  have hB := hc.eventually (eventually_cbrt_le γ intL intL_pos)
  filter_upwards [hη, hA, hB] with n hn hAn hBn
  refine ⟨hn.1, hn.2.trans ?_⟩
  apply Real.exp_le_exp.2
  linarith

/-- Decay of `c^p η exp(β c)` for a gap `0 ≤ η ≤ exp(-L c + C₁ c^{2/3})` with `β < L`. -/
lemma gap_mul_exp_tendsto {c η : ℕ → ℝ} {L C₁ β p : ℝ} (hc : Tendsto c atTop atTop) (hβ : β < L)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-L * c n + C₁ * c n ^ ((2 : ℝ) / 3))) :
    Tendsto (fun n => c n ^ p * η n * Real.exp (β * c n)) atTop (𝓝 0) := by
  have hμ : 0 < (L - β) / 2 := by linarith
  have hA := hc.eventually (eventually_two_thirds_le (L - β) C₁ (by linarith))
  have hup : Tendsto (fun n => c n ^ p * Real.exp (-((L - β) / 2) * c n)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p ((L - β) / 2) hμ).comp hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hη, hc.eventually_ge_atTop 0] with n hn hc0
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hc0 _) hn.1) (Real.exp_nonneg _)
  · filter_upwards [hη, hA, hc.eventually_ge_atTop 0] with n hn hAn hc0
    have h1 : η n * Real.exp (β * c n) ≤ Real.exp (-((L - β) / 2) * c n) := by
      calc η n * Real.exp (β * c n)
          ≤ Real.exp (-L * c n + C₁ * c n ^ ((2 : ℝ) / 3)) * Real.exp (β * c n) :=
            mul_le_mul_of_nonneg_right hn.2 (Real.exp_nonneg _)
        _ = Real.exp (-L * c n + C₁ * c n ^ ((2 : ℝ) / 3) + β * c n) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-((L - β) / 2) * c n) := Real.exp_le_exp.2 (by linarith)
    calc c n ^ p * η n * Real.exp (β * c n) = c n ^ p * (η n * Real.exp (β * c n)) := by ring
      _ ≤ c n ^ p * Real.exp (-((L - β) / 2) * c n) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc0 _)

/-- `y / exp(-s) = y exp(s)`. -/
lemma div_exp_neg' (y s : ℝ) : y / Real.exp (-s) = y * Real.exp s := by
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]

/-- `y / (exp(-s))^2 = y exp(2s)`. -/
lemma div_exp_neg_sq' (y s : ℝ) : y / (Real.exp (-s)) ^ 2 = y * Real.exp (2 * s) := by
  have h1 : (Real.exp (-s)) ^ 2 * Real.exp (2 * s) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
    congr 1; push_cast; ring
  have hne : (Real.exp (-s)) ^ 2 ≠ 0 := by positivity
  rw [div_eq_iff hne]
  linear_combination (-y) * h1

/-! ### Transfer of the integer spectra to the real raw-mass hypotheses -/

/-- The prescribed sites along a sequence: `s_i,n = F.s(c_n, z_i)`. -/
noncomputable def hbSeqSites (D : ShellHBData) (F : HBSiteFamily D) (c : ℕ → ℝ) :
    HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ :=
  fun i n => F.s (c n) i.1

lemma hbSeqSites_hs (D : ShellHBData) (F : HBSiteFamily D) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |hbSeqSites D F c i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3) :=
  fun i ε hε => hc.eventually (F.s_asymp i.1 i.2.1 i.2.2 ε hε)

lemma hbSeqSites_prescribed (D : ShellHBData) (F : HBSiteFamily D) (c : ℕ → ℝ) (n : ℕ) :
    hbPrescribedSet (hbSeqSites D F c) n = hbSiteSet D (F.s (c n)) := by
  ext t
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, i.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩

/-- `F.B` written with the prescribed-site set of `hbSeqSites`. -/
lemma HBSiteFamily.B_eq_prescribed (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D)
    (c : ℕ → ℝ) (n : ℕ) :
    F.B C (c n) = constrainedThresholdS C.src (c n) (hbPrescribedSet (hbSeqSites D F c) n) := by
  rw [hbSeqSites_prescribed]; rfl

/-- The integer spectra as crossing measures for the real raw-mass results, with `η_n = B_n - B_n^ℤ`. -/
lemma hb_int_support {C : CommonSource} {D : ShellHBData} {F : HBSiteFamily D} {c : ℕ → ℝ}
    {ν : ℕ → Measure ℝ} {η : ℕ → ℝ} (hη : ∀ n, η n = F.B C (c n) - hbIntThreshold C D F (c n))
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12), ν n = meas.ν ∧
      IsIntegerCounting meas.ν ∧
      meas.ν (hbSiteSet D (F.s (c n)) ∪ Ici (hbIntThreshold C D F (c n)))ᶜ = 0) :
    ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet (hbSeqSites D F c) n ∪
        Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet (hbSeqSites D F c) n) - η n))ᶜ = 0 := by
  filter_upwards [hν] with n hn
  obtain ⟨meas, hνn, -, hsupp⟩ := hn
  refine ⟨meas, hνn, ?_⟩
  have e : constrainedThresholdS C.src (c n) (hbPrescribedSet (hbSeqSites D F c) n) - η n =
      hbIntThreshold C D F (c n) := by
    rw [hη n, HBSiteFamily.B_eq_prescribed]; ring
  rw [e, hbSeqSites_prescribed]
  exact hsupp

/-- The gap of the integer threshold, along a sequence: `0 ≤ η_n` and the exponential rate. -/
lemma hb_int_gap_seq (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) :
    ∃ C₁ : ℝ, ∀ᶠ n in atTop, 0 ≤ F.B C (c n) - hbIntThreshold C D F (c n) ∧
      F.B C (c n) - hbIntThreshold C D F (c n) ≤
        Real.exp (-intL * c n + C₁ * c n ^ ((2 : ℝ) / 3)) := by
  obtain ⟨C₁, h⟩ := int_hb_integer_gap C D F
  have h' : ∀ᶠ x : ℝ in atTop, 0 ≤ F.B C x - hbIntThreshold C D F x ∧
      F.B C x - hbIntThreshold C D F x ≤ Real.exp (-intL * x + C₁ * x ^ ((2 : ℝ) / 3)) :=
    h.mono fun x hx => ⟨hx.2.1, hx.2.2⟩
  exact ⟨C₁, hc.eventually h'⟩

/-! ### Existence of the integer spectra -/

/-- **Integer spectra exist** (`int:hb-integer`, attainment): along a sequence `c_n → ∞` there are
integer-degeneracy crossing measures carried by `F_n ∪ [B_n^ℤ, ∞)` (the integer optimisers), for all large
`n`; the hypothesis of `int_hb_integer_clusters_src` is therefore satisfiable. -/
theorem int_hb_integer_spectra_exist (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ∃ ν : ℕ → Measure ℝ, ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12),
      ν n = meas.ν ∧ IsIntegerCounting meas.ν ∧
        meas.ν (hbSiteSet D (F.s (c n)) ∪ Ici (hbIntThreshold C D F (c n)))ᶜ = 0 := by
  have hev := hc.eventually (int_hb_integer_optimiser C D F)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hex : ∀ n : ℕ, ∃ μ : Measure ℝ, N ≤ n → ∃ meas : SourceCrossingMeasure C.src (c n / 12),
      μ = meas.ν ∧ IsIntegerCounting meas.ν ∧
        meas.ν (hbSiteSet D (F.s (c n)) ∪ Ici (hbIntThreshold C D F (c n)))ᶜ = 0 := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨⟨meas, hs, hi⟩, -⟩ := hN n hn
      exact ⟨meas.ν, fun _ => ⟨meas, rfl, hi, hs⟩⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose ν hν using hex
  exact ⟨ν, eventually_atTop.2 ⟨N, fun n hn => hν n hn⟩⟩

/-! ### The headline -/

/-- The conclusion of `int_hb_integer_clusters_src`: the cluster-mass equivalents and the exponential
concentration at the terminal node (`z_k = D.tm`) and at the subsequent nodes (`z_k ∉ D.S`) of the cluster `CD`,
for the sequence of crossing measures `ν n` at the prescribed sites `F.s (c n)` and charges `c n`. -/
def HBIntClusterClaim (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) (c : ℕ → ℝ)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (ν : ℕ → Measure ℝ) : Prop :=
  (∀ k : Fin CD.K, CD.z k = D.tm → ∀ r : ℝ, 0 < r → CD.a < D.tm - r → D.tm + r < CD.b →
    (∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|) →
      Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
          (2 * Real.pi * C.src.cardyV (c n / 12) (F.B C (c n)) * jAiry (c n) (F.B C (c n))))
        atTop (𝓝 (CD.ω k)) ∧
      ∀ α : ℝ, 0 < α → α < intL →
        Tendsto (fun n => (ν n (Icc (F.B C (c n) - Real.exp (-(α * c n)))
            (F.B C (c n) + Real.exp (-(α * c n))))).toReal /
          (2 * Real.pi * C.src.cardyV (c n / 12) (F.B C (c n)) * jAiry (c n) (F.B C (c n))))
        atTop (𝓝 (CD.ω k))) ∧
  (∀ k : Fin CD.K, CD.z k ∉ D.S → ∃ tStar : ℕ → ℝ,
    Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) ∧
    ∀ r : ℝ, 0 < r → CD.a < CD.z k - r → CD.z k + r < CD.b →
      (∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|) →
        Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
            (2 * Real.pi * C.src.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
          atTop (𝓝 (CD.ω k)) ∧
        ∀ α : ℝ, 0 < α → 2 * α < intL →
          Tendsto (fun n => (ν n (Icc (tStar n - Real.exp (-(α * c n)))
              (tStar n + Real.exp (-(α * c n))))).toReal /
            (2 * Real.pi * C.src.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
          atTop (𝓝 (CD.ω k)))

/-- **Theorem INT-3HB, cluster-mass equivalents and exponential concentration at the HB nodes**
(`int:hb-integer`; common source; every strict Hermite--Biehler level `D`; the prescribed sites `F.s`;
sequences `c_n → ∞`).  Let `ν_n` be integer-degeneracy crossing measures carried by `F_n ∪ [B_n^ℤ, ∞)`,
where `B_n = F.B C c_n` and `B_n^ℤ = hbIntThreshold C D F c_n` (in particular the integer optimisers, by
`int_hb_integer_spectra_exist`).  Then, for the cluster `CD` of `gt_hb_clusters_src` with `K` nodes:

(I) *Terminal node* (`z_k = D.tm`, `k = m_0`).  For every admissible radius `r` of the fixed window
`shrinkW (c_n) (z_k) r`, the normalised raw mass `ν_n(W_{k,n}) / (2π cardyV · jAiry)` tends to `ω_k`
(cluster-mass equivalent, `dsl:hb-near-raw`).  For every `0 < α < L(ξ_*)`, the normalised raw mass in the window
`[B_n - e^{-α n}, B_n + e^{-α n}]` tends to `ω_k` (exponential concentration, `dsl:hb-shrinking-raw`).

(II) *Subsequent nodes* (`z_k ∉ D.S`, `k > m_0`).  There are nodes `t*_{k,n}` with `u_n(t*_{k,n}) → z_k`
(the common double zeros of `gt_hb_clusters_src`) such that, for every admissible radius `r`, the normalised
fixed-window raw mass tends to `ω_k` and, for every `0 < α < L(ξ_*)/2`, the normalised raw mass in
`[t*_{k,n} - e^{-α n}, t*_{k,n} + e^{-α n}]` tends to `ω_k`.

The hypotheses are those of the real results: no rate is assumed, since the gap bound of `int_hb_integer_gap`
gives `η_n ≤ exp(-γ n^{1/3})` for every `γ` and `η_n / exp(-α n)`, `n^{1/3} η_n / exp(-2α n)` tend to zero
exactly in the stated ranges. -/
theorem int_hb_integer_clusters_src (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D))
    (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12), ν n = meas.ν ∧
      IsIntegerCounting meas.ν ∧
      meas.ν (hbSiteSet D (F.s (c n)) ∪ Ici (hbIntThreshold C D F (c n)))ᶜ = 0) :
    HBIntClusterClaim C D F c CD ν := by
  unfold HBIntClusterClaim
  -- the integer threshold gap and its rates
  obtain ⟨C₁, hgap⟩ := hb_int_gap_seq C D F hc
  obtain ⟨η, hη⟩ : ∃ η : ℕ → ℝ, ∀ n, η n = F.B C (c n) - hbIntThreshold C D F (c n) :=
    ⟨fun n => F.B C (c n) - hbIntThreshold C D F (c n), fun n => rfl⟩
  have hη_bd : ∀ᶠ n in atTop, 0 ≤ η n ∧
      η n ≤ Real.exp (-intL * c n + C₁ * c n ^ ((2 : ℝ) / 3)) := by
    filter_upwards [hgap] with n hn
    rw [hη n]; exact hn
  have hη_all := eta_le_exp_cbrt hc hη_bd
  have hη_o := (exp_rate_eta_tendsto hc one_pos (hη_all 1)).1
  have hη_nn : ∀ᶠ n in atTop, 0 ≤ η n := hη_bd.mono fun _ h => h.1
  have hνη := hb_int_support hη hν
  -- the prescribed sites of the sequence
  have hs := hbSeqSites_hs D F hc
  -- terminal node
  have hterm : ∀ k : Fin CD.K, CD.z k = D.tm → ∀ r : ℝ, 0 < r → CD.a < D.tm - r → D.tm + r < CD.b →
      (∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|) →
        Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
            (2 * Real.pi * C.src.cardyV (c n / 12) (F.B C (c n)) * jAiry (c n) (F.B C (c n))))
          atTop (𝓝 (CD.ω k)) ∧
        ∀ α : ℝ, 0 < α → α < intL →
          Tendsto (fun n => (ν n (Icc (F.B C (c n) - Real.exp (-(α * c n)))
              (F.B C (c n) + Real.exp (-(α * c n))))).toReal /
            (2 * Real.pi * C.src.cardyV (c n / 12) (F.B C (c n)) * jAiry (c n) (F.B C (c n))))
          atTop (𝓝 (CD.ω k)) := by
    intro k hk r hr ha hb' hsep
    have key : ∀ n, F.B C (c n) = constrainedThresholdS C.src (c n) (hbPrescribedSet (hbSeqSites D F c) n) :=
      fun n => HBSiteFamily.B_eq_prescribed C D F c n
    have hγ : 2 * Real.pi * r / (3 * betaTip) < 2 * Real.pi * r / (3 * betaTip) + 1 := by linarith
    have hcl := gt_hb_near_raw_terminal_exp_src C D hc hs K hK ha_lo ha_hi hb CD hCD k hk hr ha hb' hsep
      hγ (hη_all _) ν hνη
    refine ⟨?_, fun α hα hαL => ?_⟩
    · simp only [← key] at hcl
      exact hcl
    · have hh_o : Tendsto (fun n => Real.exp (-(α * c n))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (hc.const_mul_atTop hα)
      have hηh : Tendsto (fun n => η n / Real.exp (-(α * c n))) atTop (𝓝 0) := by
        refine Tendsto.congr (fun n => ?_) (gap_mul_exp_tendsto (p := 0) (β := α) hc hαL hη_bd)
        rw [Real.rpow_zero, one_mul, div_exp_neg']
      have hh_pos : ∀ᶠ n in atTop, 0 < Real.exp (-(α * c n)) :=
        Eventually.of_forall fun n => Real.exp_pos _
      have hconc := gt_hb_shrinking_raw_terminal_src C D hc hs K hK ha_lo ha_hi hb CD hCD hη_nn hη_o
        hh_pos hh_o hηh k hk hr ha hb' hsep ν hνη
      simp only [← key] at hconc
      exact hconc
  refine ⟨fun k hk r hr ha hb' hsep => hterm k hk r hr ha hb' hsep, ?_⟩
  -- subsequent nodes
  intro k hkS
  obtain ⟨tS, hA, -, hC, -, -, -⟩ :=
    gt_hb_clusters_src C D hc hs K hK ha_lo ha_hi hb CD hCD
  have htS_tend : Tendsto (fun n => uAiry (c n) (tS k n)) atTop (𝓝 (CD.z k)) := (hA k).1
  have htS_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet (hbSeqSites D F c) n)
        (constrainedThresholdS C.src (c n) (hbPrescribedSet (hbSeqSites D F c) n)) gs →
      gs (tS k n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc C.src (c n) gs) (chartUT (c n) (tS k n) : ℂ) = 2 := by
    filter_upwards [hC] with n hn gs hgs
    have := hn gs hgs k
    simp only [hkS, ite_false] at this
    exact this
  refine ⟨fun n => tS k n, htS_tend, fun r hr ha hb' hsep => ⟨?_, fun α hα hαL => ?_⟩⟩
  · have hγ : 2 * Real.pi * r / (3 * betaTip) < 2 * Real.pi * r / (3 * betaTip) + 1 := by linarith
    have hcl := gt_hb_near_raw_double_exp_src C D hc hs K hK ha_lo ha_hi hb CD hCD k hkS
      htS_tend htS_zero hr ha hb' hsep hγ (hη_all _) ν hνη
    exact hcl
  · have hh_o : Tendsto (fun n => Real.exp (-(α * c n))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hc.const_mul_atTop hα)
    have hrate : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n / (Real.exp (-(α * c n))) ^ 2) atTop
        (𝓝 0) := by
      refine Tendsto.congr (fun n => ?_)
        (gap_mul_exp_tendsto (p := (1 : ℝ) / 3) (β := 2 * α) hc (by linarith) hη_bd)
      rw [div_exp_neg_sq', mul_assoc (2 : ℝ) α (c n)]
    have hh_pos : ∀ᶠ n in atTop, 0 < Real.exp (-(α * c n)) :=
      Eventually.of_forall fun n => Real.exp_pos _
    have hconc := gt_hb_shrinking_raw_double_src C D hc hs K hK ha_lo ha_hi hb CD hCD hη_nn hη_o
      hh_pos hh_o hrate k hkS htS_tend htS_zero hr ha hb' hsep ν hνη
    exact hconc

/-- **Fixed-weight form** (`int:hb-integer` at `(H_w)`, `CommonSource.ofProblem prob`): `int_hb_integer_clusters_src`
for the common source of a fixed-weight problem `prob` (sites `F.s`, `B_n = F.B (CommonSource.ofProblem prob) c_n`,
`B_n^ℤ = hbIntThreshold (CommonSource.ofProblem prob) D F c_n`), with integer spectra in
`SourceCrossingMeasure (CommonSource.ofProblem prob).src` (the same measures as the admissible crossing measures of
`prob`, `SourceCrossingMeasure.ofAdmissible`). -/
theorem int_hb_integer_clusters_fixedWeight (prob : FixedWeightProblem) (D : ShellHBData)
    (F : HBSiteFamily D) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D))
    (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure (CommonSource.ofProblem prob).src (c n / 12),
      ν n = meas.ν ∧ IsIntegerCounting meas.ν ∧
      meas.ν (hbSiteSet D (F.s (c n)) ∪ Ici (hbIntThreshold (CommonSource.ofProblem prob) D F (c n)))ᶜ = 0) :
    HBIntClusterClaim (CommonSource.ofProblem prob) D F c CD ν :=
  int_hb_integer_clusters_src (CommonSource.ofProblem prob) D F hc K hK ha_lo ha_hi hb CD hCD hν

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_integer_spectra_exist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_integer_spectra_exist

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_integer_clusters_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_integer_clusters_src

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_integer_clusters_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_integer_clusters_fixedWeight

end FormalResearch.ModularBootstrap.Integrality
