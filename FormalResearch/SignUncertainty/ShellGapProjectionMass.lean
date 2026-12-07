module

public import FormalResearch.SignUncertainty.ShellGapOriginFloor
public import FormalResearch.SignUncertainty.ShellGapTransportExact
public import FormalResearch.SignUncertainty.ShellGapProjectionWitness

/-!
# `cor:ce-projection-mass` (Paper I, `ce_projection_mass.tex`)

Source: `CFT/sign_uncertainty/paper/ce_projection_mass.tex`, `cor:ce-projection-mass` and its proof, on
top of `thm:ce-physical-profile` / `thm:ce-shell-gap` (`hankelShellGap_sub`, `hankelOriginFloor_proved`).

`HankelProjectionMass D` is the Hankel form of the corollary at the sites of `D : ShellHBData`
(integer `d_k = 2 c_k`, hypotheses of `HankelOriginFloor`).  In the normalisation `M[f_c] = 1`,
`f_c = ĥ_c - h_c`, along a subsequence `K`: the window profiles of `ĥ_c` and `f_c` converge locally
uniformly to `S` and `2 Q_∞`, `(S, Q_∞)` solve `eq:ce-laplace-constraint` with the exact negative mass
`∫_v^∞ (2 Q_∞)_- = 1/2`; the ratios `M[p_c]/M[q_c]` and `h_c(0)/M[f_c]` are bounded; the negative parts of
the normalised difference profile converge in `L¹` to `(2 Q_∞)_-`; the positive mass escaping outside
`[-m, m]` (first `c → ∞` along the subsequence, then `m → ∞`) is `-∫ 2 Q_∞`; the difference profiles
converge in `L¹` iff `∫ 2 Q_∞ = 0`; and `liminf h_c(0)/M[f_c] ≥ ‖S‖₁ ≥ sup_{y>0} ℒ_y(2 Q_∞)`.
`ceProjectionMass_proved` adds the feasibility clause (`projectionMass_feasible_iff`) and the positivity
of weak witnesses far to the right (`isAiryWeakWitness_pos_far`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.Special

/-- The four hypotheses of `mass_transport` for the normalised profile `Ψ_{q_n}/μ_n`, `μ_n = M[q_n]`
(extracted from `limit_transport`). -/
lemma limit_transport_hyps {c μ T ε : ℕ → ℝ} {q : ℕ → ℝ → ℝ} {ustar : ℝ}
    (hc : Tendsto c atTop atTop) (hcpos : ∀ k, 0 < c k)
    (hq : ∀ k, IsHankelEigenfn (c k) (-1) (q k)) (hμ : ∀ k, μ k = hankelMass (c k) (q k))
    (hμpos : ∀ k, 0 < μ k)
    (hzero : ∀ k, ∫ Δ in Ioi (0 : ℝ), q k Δ * hankelRho0 (c k) Δ = 0)
    (hε : Tendsto ε atTop (𝓝 0))
    (hT : ∀ k, T k ≤ c k / Real.pi ^ 2 - (ustar / hankelBeta1) * c k ^ (1 / 3 : ℝ) +
      ε k * c k ^ (1 / 3 : ℝ))
    (hqnn : ∀ k Δ, T k ≤ Δ → 0 ≤ q k Δ) :
    (∀ n, Integrable (fun u => hankelWindowProfile (c n) (q n) u / μ n)) ∧
    (∀ n, ∫ u, hankelWindowProfile (c n) (q n) u / μ n = 0) ∧
    (∀ n, ∫ u, |hankelWindowProfile (c n) (q n) u / μ n| = 1) ∧
    (∀ a < ustar, ∀ᶠ n in atTop, ∀ u ≤ a, 0 ≤ hankelWindowProfile (c n) (q n) u / μ n) ∧
    (∀ δ > 0, ∃ b₀ : ℝ, ∀ b ≥ b₀, ∀ᶠ n in atTop,
      ∫ u in Ioi b, |hankelWindowProfile (c n) (q n) u / μ n| ≤ δ) := by
  refine ⟨fun n => ((integrable_hankelWindowProfile_iff (hcpos n) (q n)).2 (hq n).int).div_const _,
    fun n => ?_, fun n => ?_, fun a ha => ?_, fun δ hδ => ?_⟩
  · rw [integral_div, integral_hankelWindowProfile (hcpos n), hzero n, zero_div]
  · simp_rw [abs_div, abs_of_pos (hμpos n)]
    rw [integral_div, integral_abs_hankelWindowProfile (hcpos n), ← hμ n]
    exact div_self (hμpos n).ne'
  · have hpos : 0 < (ustar - a) / hankelBeta1 := div_pos (sub_pos.2 ha) hankelBeta1_pos
    filter_upwards [hε.eventually (Iio_mem_nhds hpos)] with n hn u hu
    refine div_nonneg (hankelWindowProfile_nonneg_of (hcpos n) fun _ => ?_) (hμpos n).le
    exact hqnn n _ (winDelta_ge (hcpos n) (hT n) hn.le hu)
  · have t1 : Tendsto (fun x : ℝ => 8 * Real.exp (-5 * x ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (3 / 2 : ℝ)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num)
      have h2 : Tendsto (fun x : ℝ => -5 * x ^ (3 / 2 : ℝ)) atTop atBot :=
        h1.const_mul_atTop_of_neg (by norm_num)
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul 8
    obtain ⟨R₀, hR₀1, hR₀⟩ : ∃ R₀ : ℝ, 1 ≤ R₀ ∧ 8 * Real.exp (-5 * R₀ ^ (3 / 2 : ℝ)) ≤ δ / 2 := by
      obtain ⟨x, h1, h2⟩ := ((eventually_ge_atTop (1 : ℝ)).and
        (t1.eventually (Iic_mem_nhds (half_pos hδ)))).exists
      exact ⟨x, h1, h2⟩
    refine ⟨R₀ * hankelBeta1, fun b hb => ?_⟩
    have hβ := hankelBeta1_pos
    set R : ℝ := b / hankelBeta1 with hR
    have hRb : R * hankelBeta1 = b := by rw [hR]; field_simp
    have hR₀R : R₀ ≤ R := by rw [hR, le_div_iff₀ hβ]; exact hb
    have e1 : 8 * Real.exp (-5 * R ^ (3 / 2 : ℝ)) ≤ δ / 2 := by
      refine le_trans ?_ hR₀
      have : R₀ ^ (3 / 2 : ℝ) ≤ R ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hR₀R (by norm_num)
      have := Real.exp_le_exp.mpr (by linarith : -5 * R ^ (3 / 2 : ℝ) ≤ -5 * R₀ ^ (3 / 2 : ℝ))
      linarith
    have t2 : Tendsto (fun n => 8 * Real.exp (-(1 / 25) * c n)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => -(1 / 25) * c n) atTop atBot :=
        hc.const_mul_atTop_of_neg (by norm_num)
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul 8
    filter_upwards [hc.eventually_ge_atTop 56, t2.eventually (Iic_mem_nhds (half_pos hδ))] with n hn56 hn2
    have hc0 := hcpos n
    have hμn := hμpos n
    have hdl := deep_lobe_mass_thm hn56 (hq n) (Or.inr rfl) (R := R) (by linarith)
    simp_rw [abs_div, abs_of_pos hμn]
    rw [integral_div, ← hRb, integral_tail_abs_hankelWindowProfile hc0 (q n) R, div_le_iff₀ hμn]
    refine hdl.trans ?_
    rw [← hμ n]
    nlinarith

/-- `f_c = ĥ_c - h_c` for a Hankel profile `h_c = G` (`ĥ_c = 𝓗_c G`). -/
noncomputable def hankelDiff (c : ℝ) (G : ℝ → ℝ) : ℝ → ℝ :=
  fun Δ => besselHankelTransform c G Δ - G Δ

/-- The normalised window profile `Ψ_{f_c}/M[f_c]` of the difference `f_c = ĥ_c - h_c`. -/
noncomputable def hankelDiffProfile (c : ℝ) (G : ℝ → ℝ) (u : ℝ) : ℝ :=
  hankelWindowProfile c (hankelDiff c G) u / hankelMass c (hankelDiff c G)

/-- The normalised window profile `Ψ_{ĥ_c}/M[f_c]` of `ĥ_c = 𝓗_c G`. -/
noncomputable def hankelHatProfile (c : ℝ) (G : ℝ → ℝ) (u : ℝ) : ℝ :=
  hankelWindowProfile c (besselHankelTransform c G) u / hankelMass c (hankelDiff c G)

/-- **`cor:ce-projection-mass`, Hankel form** (`ce_projection_mass.tex`): the extraction, the exact
negative mass, the `L¹` convergence of the negative parts, the escaping positive mass, the `L¹`
criterion and the origin floor `liminf h_c(0)/M[f_c] ≥ ‖S‖₁ ≥ sup_{y>0} ℒ_y(2 Q_∞)`; the hypotheses are
those of `HankelOriginFloor`.  Here `S` is the limit of `Ψ_ĥ/M[f]` and `2 Q_∞` the limit of `Ψ_f/M[f]`
(so `P_∞ = S - Q_∞`), and `Q` is the paper's `Q_∞`. -/
def HankelProjectionMass (D : ShellHBData) : Prop :=
  ∀ r : ℝ → ℕ → ℝ,
    (∀ t : ℝ, Tendsto (fun d : ℕ => r t d / ((d : ℝ) / 2) ^ (1 / 3 : ℝ)) atTop (𝓝 0)) →
    ∀ (u_star : ℝ) (dk : ℕ → ℕ), Tendsto dk atTop atTop → (∀ k, 2 ≤ dk k) →
      ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) →
        ∀ (G : ℕ → ℝ → ℝ) (T : ℕ → ℝ), (∀ k, HankelShellProfile ((dk k : ℝ) / 2) (T k) (G k)) →
          (∀ k, ∀ t ∈ D.S, t ≠ D.tm → 0 ≤ shellSite t (r t) (dk k) →
            G k (shellSite t (r t) (dk k)) ≤ 0) →
          (∀ k, T k ≤ (dk k : ℝ) / (2 * π ^ 2) - (u_star / hankelBeta1) * ((dk k : ℝ) / 2) ^ (1 / 3 : ℝ)
            + ε k * ((dk k : ℝ) / 2) ^ (1 / 3 : ℝ)) →
          ∃ (K : ℕ → ℕ) (S Q : ℂ → ℂ), StrictMono K ∧ TwoProfileFeasibleWitness D u_star S Q ∧
            TendstoLocallyUniformlyOn
              (fun n u => hankelHatProfile ((dk (K n) : ℝ) / 2) (G (K n)) u)
              (fun u => (S (u : ℂ)).re) atTop univ ∧
            TendstoLocallyUniformlyOn
              (fun n u => hankelDiffProfile ((dk (K n) : ℝ) / 2) (G (K n)) u)
              (fun u => ((2 : ℂ) * Q (u : ℂ)).re) atTop univ ∧
            TendstoLocallyUniformlyOn
              (fun n u => hankelWindowProfile ((dk (K n) : ℝ) / 2)
                  (hankelPlus ((dk (K n) : ℝ) / 2) (G (K n))) u /
                hankelMass ((dk (K n) : ℝ) / 2) (hankelDiff ((dk (K n) : ℝ) / 2) (G (K n))))
              (fun u => (S (u : ℂ) - Q (u : ℂ)).re) atTop univ ∧
            TendstoLocallyUniformlyOn
              (fun n u => hankelWindowProfile ((dk (K n) : ℝ) / 2)
                  (hankelMinus ((dk (K n) : ℝ) / 2) (G (K n))) u /
                hankelMass ((dk (K n) : ℝ) / 2) (hankelDiff ((dk (K n) : ℝ) / 2) (G (K n))))
              (fun u => (Q (u : ℂ)).re) atTop univ ∧
            (∃ C : ℝ, ∀ k, hankelMass ((dk k : ℝ) / 2) (hankelPlus ((dk k : ℝ) / 2) (G k)) ≤
              C * hankelMass ((dk k : ℝ) / 2) (hankelMinus ((dk k : ℝ) / 2) (G k))) ∧
            (∃ B : ℝ, ∀ k, G k 0 / hankelMass ((dk k : ℝ) / 2) (hankelDiff ((dk k : ℝ) / 2) (G k)) ≤ B) ∧
            (∫ u in Ioi u_star, max (-((2 : ℂ) * Q (u : ℂ)).re) 0 = 1 / 2) ∧
            Tendsto (fun n => ∫ u : ℝ, |max (-hankelDiffProfile ((dk (K n) : ℝ) / 2) (G (K n)) u) 0 -
                max (-((2 : ℂ) * Q (u : ℂ)).re) 0|) atTop (𝓝 0) ∧
            (∃ e : ℕ → ℝ, (∀ m : ℕ, Tendsto (fun n => ∫ u in (Icc (-(m : ℝ)) m)ᶜ,
                max (hankelDiffProfile ((dk (K n) : ℝ) / 2) (G (K n)) u) 0) atTop (𝓝 (e m))) ∧
              Tendsto e atTop (𝓝 (-∫ u : ℝ, ((2 : ℂ) * Q (u : ℂ)).re))) ∧
            (Tendsto (fun n => ∫ u : ℝ, |hankelDiffProfile ((dk (K n) : ℝ) / 2) (G (K n)) u -
                ((2 : ℂ) * Q (u : ℂ)).re|) atTop (𝓝 0) ↔ ∫ u : ℝ, ((2 : ℂ) * Q (u : ℂ)).re = 0) ∧
            ((((∫ u : ℝ, ‖S (u : ℂ)‖ : ℝ)) : EReal) ≤
              liminf (fun n => ((G (K n) 0 /
                hankelMass ((dk (K n) : ℝ) / 2) (hankelDiff ((dk (K n) : ℝ) / 2) (G (K n))) : ℝ) : EReal))
                atTop) ∧
            ((⨆ (y : ℝ) (_ : 0 < y), ((airyLaplace (fun u => ((2 : ℂ) * Q (u : ℂ)).re) y : ℝ) : EReal)) ≤
              (((∫ u : ℝ, ‖S (u : ℂ)‖ : ℝ)) : EReal))

/-- **`cor:ce-projection-mass`, Hankel form**, proved (see `HankelProjectionMass`): the extraction and
origin floor are `hankelOriginFloor_proved`; the exact mass, the `L¹` statements and the escaping mass are
`mass_transport_exact` applied to `Ψ_f/M[f] = Ψ_q/M[q]`; `‖S‖₁ ≤ liminf h_c(0)/M[f_c]` is the Fatou step
and `sup_y ℒ_y(2 Q_∞) ≤ ‖S‖₁` is `ℒ_y(2Q) = ℒ_y(S) - ℒ_y(H) ≤ ℒ_y(S) ≤ ‖S‖₁` (`gt:3.1`). -/
theorem hankelProjectionMass_proved (D : ShellHBData) : HankelProjectionMass D := by
  have Hrc := radial_compactness
  intro r hr u_star dk hdk h2 ε hε G T hP hshell hT
  obtain ⟨K, S, Q, hK, hw, hlocS, hlocf, ⟨B, hB⟩, -⟩ :=
    hankelOriginFloor_proved D r hr u_star dk hdk h2 ε hε G T hP hshell hT
  obtain ⟨C, hC⟩ := hankelShell_mass_ratio_bdd Hrc hdk h2 hε hP hT
  have hKt : Tendsto K atTop atTop := hK.tendsto_atTop
  have hcpos : ∀ k, 0 < (dk k : ℝ) / 2 := fun k => by
    have : (2 : ℝ) ≤ dk k := by exact_mod_cast h2 k
    positivity
  have hc : Tendsto (fun k => (dk k : ℝ) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hdk).atTop_div_const (by norm_num)
  have hq : ∀ k, IsHankelEigenfn ((dk k : ℝ) / 2) (-1) (hankelMinus ((dk k : ℝ) / 2) (G k)) :=
    fun k => (hP k).minus (h2 k)
  have hμpos : ∀ k, 0 < hankelMass ((dk k : ℝ) / 2) (hankelMinus ((dk k : ℝ) / 2) (G k)) := fun k =>
    hankelMass_pos_of_continuousOn (hcpos k) ((hP k).minus (h2 k)).cont ((hP k).minus (h2 k)).int
      ((hP k).minus_ne_zero (h2 k))
  have hfq : ∀ k, hankelDiff ((dk k : ℝ) / 2) (G k) =
      fun Δ => (2 : ℝ) * hankelMinus ((dk k : ℝ) / 2) (G k) Δ := fun k => by
    funext Δ; unfold hankelDiff hankelMinus; ring
  have hhat : ∀ k, besselHankelTransform ((dk k : ℝ) / 2) (G k) =
      fun Δ => hankelPlus ((dk k : ℝ) / 2) (G k) Δ + hankelMinus ((dk k : ℝ) / 2) (G k) Δ := fun k => by
    funext Δ; unfold hankelPlus hankelMinus; ring
  have hMf : ∀ k, hankelMass ((dk k : ℝ) / 2) (hankelDiff ((dk k : ℝ) / 2) (G k)) =
      2 * hankelMass ((dk k : ℝ) / 2) (hankelMinus ((dk k : ℝ) / 2) (G k)) := fun k => by
    rw [hfq k, hankelMass_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hMfpos : ∀ k, 0 < hankelMass ((dk k : ℝ) / 2) (hankelDiff ((dk k : ℝ) / 2) (G k)) := fun k => by
    rw [hMf k]; exact mul_pos two_pos (hμpos k)
  have hdiff_eq : ∀ k u, hankelDiffProfile ((dk k : ℝ) / 2) (G k) u =
      hankelWindowProfile ((dk k : ℝ) / 2) (hankelMinus ((dk k : ℝ) / 2) (G k)) u /
        hankelMass ((dk k : ℝ) / 2) (hankelMinus ((dk k : ℝ) / 2) (G k)) := by
    intro k u
    unfold hankelDiffProfile
    rw [hMf k, hfq k, hankelWindowProfile_smul]
    have := (hμpos k).ne'
    field_simp
  have hTc : ∀ k, T k ≤ ((dk k : ℝ) / 2) / Real.pi ^ 2 - (u_star / hankelBeta1) *
      ((dk k : ℝ) / 2) ^ (1 / 3 : ℝ) + ε k * ((dk k : ℝ) / 2) ^ (1 / 3 : ℝ) := fun k => by
    have := hT k
    rwa [show (dk k : ℝ) / (2 * Real.pi ^ 2) = ((dk k : ℝ) / 2) / Real.pi ^ 2 by rw [div_div]] at this
  have hqnn : ∀ k Δ, T k ≤ Δ → 0 ≤ hankelMinus ((dk k : ℝ) / 2) (G k) Δ := fun k Δ hΔ =>
    (abs_nonneg _).trans ((hP k).abs_plus_le_minus hΔ)
  have hzero : ∀ k, ∫ Δ in Ioi (0 : ℝ), hankelMinus ((dk k : ℝ) / 2) (G k) Δ *
      hankelRho0 ((dk k : ℝ) / 2) Δ = 0 := fun k => (hP k).integral_minus_eq_zero (h2 k)
  have hε' : Tendsto (fun n => ε (K n)) atTop (𝓝 0) := hε.comp hKt
  obtain ⟨hPcl, hQcl, hPnn, -, -, -, -, -, hlap⟩ := id hw
  have hQc : Continuous (fun u : ℝ => ((2 : ℂ) * Q (u : ℂ)).re) :=
    Complex.continuous_re.comp (continuous_const.mul (hQcl.1.continuous.comp Complex.continuous_ofReal))
  have hQi : Integrable (fun u : ℝ => ((2 : ℂ) * Q (u : ℂ)).re) :=
    (hQcl.2.1.const_mul (2 : ℂ)).re
  have hlocq : TendstoLocallyUniformlyOn
      (fun n u => hankelWindowProfile ((dk (K n) : ℝ) / 2)
          (hankelMinus ((dk (K n) : ℝ) / 2) (G (K n))) u /
        hankelMass ((dk (K n) : ℝ) / 2) (hankelMinus ((dk (K n) : ℝ) / 2) (G (K n))))
      (fun u => ((2 : ℂ) * Q (u : ℂ)).re) atTop univ :=
    hlocf.congr (fun n u _ => hdiff_eq (K n) u)
  obtain ⟨hΦi, hzero', habs, hleft, htail⟩ := limit_transport_hyps
    (c := fun n => (dk (K n) : ℝ) / 2)
    (μ := fun n => hankelMass ((dk (K n) : ℝ) / 2) (hankelMinus ((dk (K n) : ℝ) / 2) (G (K n))))
    (T := fun n => T (K n)) (ε := fun n => ε (K n))
    (q := fun n => hankelMinus ((dk (K n) : ℝ) / 2) (G (K n))) (ustar := u_star)
    (hc.comp hKt) (fun n => hcpos (K n)) (fun n => hq (K n)) (fun n => rfl) (fun n => hμpos (K n))
    (fun n => hzero (K n)) hε' (fun n => hTc (K n)) (fun n => hqnn (K n))
  obtain ⟨-, hmass, hnegL1, hesc, hiff⟩ := mass_transport_exact
    (Φ := fun n u => hankelWindowProfile ((dk (K n) : ℝ) / 2)
          (hankelMinus ((dk (K n) : ℝ) / 2) (G (K n))) u /
        hankelMass ((dk (K n) : ℝ) / 2) (hankelMinus ((dk (K n) : ℝ) / 2) (G (K n))))
    hQc hQi hΦi hlocq hzero' habs hleft htail
  -- the origin-floor chain `liminf ≥ ‖S‖₁ ≥ sup`
  have hnorm : ∫ u : ℝ, ‖S (u : ℂ)‖ = ∫ u : ℝ, (S (u : ℂ)).re := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show ‖S (u : ℂ)‖ = (S (u : ℂ)).re
    rw [← Complex.abs_re_eq_norm.mpr (hPcl.2.2.2 u), abs_of_nonneg (hPnn u)]
  have hlocq' : TendstoLocallyUniformlyOn
      (fun n u => hankelWindowProfile ((dk (K n) : ℝ) / 2)
          (hankelMinus ((dk (K n) : ℝ) / 2) (G (K n))) u /
        hankelMass ((dk (K n) : ℝ) / 2) (hankelDiff ((dk (K n) : ℝ) / 2) (G (K n))))
      (fun u => (Q (u : ℂ)).re) atTop univ := by
    have h1 := tlu_const_mul (1 / 2 : ℝ)
      (hlocf : TendstoLocallyUniformlyOn
        (fun n u => hankelDiffProfile ((dk (K n) : ℝ) / 2) (G (K n)) u)
        (fun u => ((2 : ℂ) * Q (u : ℂ)).re) atTop univ)
    refine (h1.congr (fun n u _ => ?_)).congr_right (fun u _ => ?_)
    · show 1 / 2 * hankelDiffProfile ((dk (K n) : ℝ) / 2) (G (K n)) u = _
      rw [hdiff_eq (K n) u, hMf (K n)]
      have := (hμpos (K n)).ne'
      field_simp
    · simp [Complex.mul_re]
  have hlocp' : TendstoLocallyUniformlyOn
      (fun n u => hankelWindowProfile ((dk (K n) : ℝ) / 2)
          (hankelPlus ((dk (K n) : ℝ) / 2) (G (K n))) u /
        hankelMass ((dk (K n) : ℝ) / 2) (hankelDiff ((dk (K n) : ℝ) / 2) (G (K n))))
      (fun u => (S (u : ℂ) - Q (u : ℂ)).re) atTop univ := by
    have hlocS' : TendstoLocallyUniformlyOn
        (fun n u => hankelHatProfile ((dk (K n) : ℝ) / 2) (G (K n)) u)
        (fun u => (S (u : ℂ)).re) atTop univ := hlocS
    refine ((hlocS'.sub hlocq').congr (fun n u _ => ?_)).congr_right (fun u _ => ?_)
    · show hankelHatProfile ((dk (K n) : ℝ) / 2) (G (K n)) u -
        hankelWindowProfile ((dk (K n) : ℝ) / 2) (hankelMinus ((dk (K n) : ℝ) / 2) (G (K n))) u /
          hankelMass ((dk (K n) : ℝ) / 2) (hankelDiff ((dk (K n) : ℝ) / 2) (G (K n))) = _
      unfold hankelHatProfile
      rw [hhat (K n), hankelWindowProfile_add]
      ring
    · simp [Complex.sub_re]
  refine ⟨K, S, Q, hK, hw, hlocS, hlocf, hlocp', hlocq', ⟨C, hC⟩, ⟨B, hB⟩, hmass, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hdiff_eq]; exact hnegL1
  · obtain ⟨e, he1, he2⟩ := hesc
    exact ⟨e, fun m => by simp only [hdiff_eq]; exact he1 m, he2⟩
  · simp only [hdiff_eq]; exact hiff
  · refine coe_le_liminf_of_forall_add fun ε' hε' => ?_
    have hSi : Integrable fun u : ℝ => (S (u : ℂ)).re := by simpa using hPcl.2.1.re
    have hΦi' : ∀ n, Integrable (fun u => hankelHatProfile ((dk (K n) : ℝ) / 2) (G (K n)) u) :=
      fun n => ((integrable_hankelWindowProfile_iff (hcpos (K n)) _).2 (hP (K n)).int_hat).div_const _
    have hΦnn : ∀ n u, 0 ≤ hankelHatProfile ((dk (K n) : ℝ) / 2) (G (K n)) u := fun n u =>
      div_nonneg (hankelWindowProfile_nonneg_of (hcpos (K n))
        (fun hpos => (hP (K n)).nonneg_hat _ hpos.le)) (hMfpos (K n)).le
    have hint : ∀ n, ∫ u, hankelHatProfile ((dk (K n) : ℝ) / 2) (G (K n)) u =
        G (K n) 0 / hankelMass ((dk (K n) : ℝ) / 2) (hankelDiff ((dk (K n) : ℝ) / 2) (G (K n))) :=
      fun n => by
        unfold hankelHatProfile
        rw [integral_div, integral_hankelWindowProfile (hcpos (K n)),
          (hP (K n)).integral_hat_eq (h2 (K n))]
    filter_upwards [integral_le_add_of_locunif hSi hΦi' hΦnn hlocS hε'] with n hn
    rw [hint n, hnorm] at *
    linarith
  · refine iSup₂_le fun y hy => ?_
    refine EReal.coe_le_coe_iff.2 ?_
    have hi1 := hPcl.integrable_exp_nonneg hy.le
    have hi2 : Integrable (fun u : ℝ => ((2 : ℂ) * Q (u : ℂ)).re * Real.exp (y * u)) :=
      ((hQcl.integrable_exp_nonneg hy.le).const_mul 2).congr
        (Eventually.of_forall fun u => by simp [Complex.mul_re]; ring)
    have hl := hlap y hy.le
    have hsplit : ∫ u : ℝ, (S (u : ℂ) - 2 * Q (u : ℂ)).re * Real.exp (y * u) =
        (∫ u : ℝ, (S (u : ℂ)).re * Real.exp (y * u)) -
          ∫ u : ℝ, ((2 : ℂ) * Q (u : ℂ)).re * Real.exp (y * u) := by
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [Complex.sub_re]
      ring
    have hL1 : airyLaplace (fun u => ((2 : ℂ) * Q (u : ℂ)).re) y ≤
        airyLaplace (fun u => (S (u : ℂ)).re) y := by
      unfold airyLaplace
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith
    exact hL1.trans (airyLaplace_re_le_l1 hPcl hy.le)

/-- **`cor:ce-projection-mass`** (Paper I, `ce_projection_mass.tex`; Hankel form at the sites of
`D : ShellHBData`, integer `d = 2c`; `S_0 = D.S \ {t_m}`): the Hankel extraction and its `L¹`, mass and
origin-floor statements (`HankelProjectionMass`); the system `eq:ce-laplace-constraint` with
`∫_v^∞ (2Q_∞)_- = 1/2` is feasible exactly when there is a weak witness for `S_0` at `v`
(`projectionMass_feasible_iff`); and every weak witness takes positive values arbitrarily far to the right
(`isAiryWeakWitness_pos_far`). Scope: integer `d`, sites of a `ShellHBData` (the paper allows real `c` and a
general `S_0`). -/
theorem ceProjectionMass_proved (D : ShellHBData) :
    HankelProjectionMass D ∧
    (∀ ustar : ℝ, (∃ P Q : ℂ → ℂ, TwoProfileFeasibleWitness D ustar P Q ∧
        ∫ u in Ioi ustar, max (-((2 : ℂ) * Q (u : ℂ)).re) 0 = 1 / 2) ↔
      ∃ H : ℂ → ℂ, IsAiryWeakWitness ((D.S : Set ℝ) \ {D.tm}) ustar H) ∧
    (∀ (ustar : ℝ) (H : ℂ → ℂ), IsAiryWeakWitness ((D.S : Set ℝ) \ {D.tm}) ustar H →
      ∀ U : ℝ, ∃ x : ℝ, U < x ∧ 0 < (H (x : ℂ)).re) :=
  ⟨hankelProjectionMass_proved D, projectionMass_feasible_iff D,
    fun _ _ hH U => isAiryWeakWitness_pos_far hH U⟩

/-- info: 'FormalResearch.SignUncertainty.hankelProjectionMass_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hankelProjectionMass_proved

/-- info: 'FormalResearch.SignUncertainty.ceProjectionMass_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceProjectionMass_proved

end FormalResearch.SignUncertainty
