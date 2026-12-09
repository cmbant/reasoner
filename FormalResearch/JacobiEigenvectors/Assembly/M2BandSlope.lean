module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordSoftC6
public import FormalResearch.JacobiEigenvectors.TheoremA.ActionDerivative
public import FormalResearch.JacobiEigenvectors.TheoremA.SpectrumAssemblyLower
public import FormalResearch.JacobiEigenvectors.TheoremA.CorEigenInverseSlope
public import FormalResearch.JacobiEigenvectors.TheoremA.CorEigenInverse
public import FormalResearch.JacobiEigenvectors.TheoremA.CorEigenCount
public import FormalResearch.JacobiEigenvectors.TheoremA.CorEigenGapM
public import FormalResearch.JacobiEigenvectors.TheoremB.NegColumns

/-!
# Paper J, Milestone M2 (part 1): unconditional `BandSlope` and `cor:eigen` (b)–(d)

Source: Paper J `main_results.tex` `cor:eigen` (b)–(d); `thmA.tex` / `app_thmA.tex` Section
"Proof of Corollary `cor:eigen`", Step 3 ("the slope").

## Proved here (guard-verified, no chart or phase premise)

* `bandSlope_unconditional`: `BandSlope G K S` (`-S_0' ≥ 2 c_0 > 0` uniformly on the closed band
  `[X_s^-(μ), X_s^+(μ)]`, `μ ∈ K`) directly from `IsCompact K`, `HypOn G K`, `DM G K 0`,
  `0 < δ`, `SmoothExt G K M S δ Cn`, and `ActionFormula G K S`.
  - Near the upper and lower soft edges (`[X_s^+ - δ_up, X_s^+]` and `[X_s^-, X_s^- + δ_lo]`):
    `softPCCoordC6_of_reg` (`Charts/PCCoordSoftC6.lean`, needing `PrincipalReg _ K 11`, supplied by
    `DM G K 0` since `regBudget 0 = 14 ≥ 11`) identifies `S_0` with `π μ_0(X_s^+ - X)` (resp.
    `π L - π μ_0^{neg}(X - X_s^-)`), giving `-S_0' ≥ π c_{μ_0} > 0`.
  - On the compact interior band `{(μ, X) : μ ∈ K, X ∈ [X_s^- + δ_lo/2, X_s^+ - δ_up/2]}`:
    `-S_0'(X) = ∫_{u_-}^{u_+} T^{-1/2} du` (`actionS0_hasDerivAt`), and a finite open cover of the
    compact interior band by neighbourhoods where `T > 0` on a fixed subinterval `[u_mid - r, u_mid + r]`
    gives `∫_{u_-}^{u_+} T^{-1/2} du ≥ 2 r / √M_E > 0`.
  - The closed band follows by continuity of `deriv (S 0 μ)`.
* `corEigenInverse_m2` (**`cor:eigen` (b)**, all `M`): unconditional.
* `corEigenGap1_m2` (**`cor:eigen` (c)**, first part): unconditional.
* `corEigenGapM_m2` (**`cor:eigen` (c)**, general `M`): unconditional (`corEigenGapM`).
* `corEigenCount_m2` (**`cor:eigen` (d)**): unconditional.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology MeasureTheory FormalResearch.JacobiEigenvectors.Setting
  FormalResearch.JacobiEigenvectors.Charts FormalResearch.JacobiEigenvectors.TheoremB

variable {Par : Type*} [TopologicalSpace Par]

/-! ### Helper: `PrincipalReg` from `DM _ _ 0` and for `negFamily` -/

private lemma principalReg11_of_dm0 {G : SymbolFamily Par} {K : Set Par} (hD0 : DM G K 0) :
    PrincipalReg G K 11 := by
  have h0 := hD0.reg 0 le_rfl
  have hr : 11 ≤ regBudget 0 - 5 * (0 / 2) := by unfold regBudget; omega
  exact principalReg_mono h0 hr

private lemma principalReg_neg {G : SymbolFamily Par} {K : Set Par} {r : ℕ}
    (hR : PrincipalReg G K r) : PrincipalReg (negFamily G) K r := by
  refine ⟨hR.1, ⟨fun μ hμ => (hR.2.1 μ hμ).neg, fun i hi => ?_⟩⟩
  have hcont := (hR.2.2 i hi).neg
  refine hcont.congr fun p _ => ?_
  show iteratedDerivWithin i (fun u => -G.B 0 p.1 u) (Icc 0 G.L) p.2 =
    -iteratedDerivWithin i (G.B 0 p.1) (Icc 0 G.L) p.2
  exact iteratedDerivWithin_neg (f := G.B 0 p.1)

omit [TopologicalSpace Par] in
private lemma negFamily_bandHi' (G : SymbolFamily Par) (μ : Par) :
    (negFamily G).bandHi μ = -G.bandLo μ := by
  unfold SymbolFamily.bandHi SymbolFamily.bandLo negFamily Xsp Xsm fPlus fMinus
  simp only
  have h : (fun u => -G.B 0 μ u + 2 * Real.sqrt (E0 G.L (G.G 0 μ) u)) '' Icc 0 G.L =
      (fun x => -x) '' ((fun u => G.B 0 μ u - 2 * Real.sqrt (E0 G.L (G.G 0 μ) u)) '' Icc 0 G.L) := by
    rw [← Set.image_comp]; congr 1; funext u; simp; ring
  have hs : sSup ((fun x => -x) '' ((fun u => G.B 0 μ u - 2 * Real.sqrt (E0 G.L (G.G 0 μ) u)) '' Icc 0 G.L)) =
      -sInf ((fun u => G.B 0 μ u - 2 * Real.sqrt (E0 G.L (G.G 0 μ) u)) '' Icc 0 G.L) := by
    open scoped Pointwise in
    rw [Set.image_neg_eq_neg, Real.sSup_neg]
  rw [h, hs]

private lemma exists_uc_η_of_hyp' {G : SymbolFamily Par} {K : Set Par}
    (hK : IsCompact K) (hH : HypOn G K) (hR2 : PrincipalReg G K 2) :
    ∃ (uc : Par → ℝ) (η : ℝ), 0 < η ∧
      (∀ μ ∈ K, 0 < uc μ ∧ uc μ < G.L ∧ fPlus G.L (G.G 0 μ) (G.B 0 μ) (uc μ) = G.bandHi μ) ∧
      (∀ μ ∈ K, 0 < uc μ - 2 * η ∧ uc μ + 2 * η < G.L) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨fun _ => G.L / 2, G.L / 8, by have := G.L_pos; positivity,
      fun _ h => h.elim, fun _ h => h.elim⟩
  obtain ⟨gstar, hHg⟩ := hH
  have hex : ∀ μ : Par, ∃ u : ℝ, μ ∈ K →
      0 < u ∧ u < G.L ∧ fPlus G.L (G.G 0 μ) (G.B 0 μ) u = G.bandHi μ := fun μ => by
    by_cases hμ : μ ∈ K
    · obtain ⟨u, hu0, huL, hiff, -⟩ := (hHg μ hμ).H3p
      exact ⟨u, fun _ => ⟨hu0, huL, (hiff u ⟨hu0.le, huL.le⟩).mpr rfl⟩⟩
    · exact ⟨G.L / 2, fun h => (hμ h).elim⟩
  choose uc huc using hex
  have huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < G.L ∧
      fPlus G.L (G.G 0 μ) (G.B 0 μ) (uc μ) = G.bandHi μ := fun μ hμ => huc μ hμ
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp G ⟨gstar, hHg⟩ hR2 uc huc_spec
  have hmargin_cont : ContinuousOn (fun μ => min (uc μ) (G.L - uc μ)) K :=
    huc_cont.inf (continuousOn_const.sub huc_cont)
  obtain ⟨μ0, hμ0, hmin⟩ := hK.exists_isMinOn hKne hmargin_cont
  set m0 : ℝ := min (uc μ0) (G.L - uc μ0)
  have hm0 : 0 < m0 := lt_min (huc_spec μ0 hμ0).1 (by linarith [(huc_spec μ0 hμ0).2.1])
  refine ⟨uc, m0 / 4, by positivity, huc_spec, fun μ hμ => ?_⟩
  have hle : m0 ≤ min (uc μ) (G.L - uc μ) := hmin hμ
  have h1 : m0 ≤ uc μ := hle.trans (min_le_left _ _)
  have h2 : m0 ≤ G.L - uc μ := hle.trans (min_le_right _ _)
  constructor <;> linarith

/-! ### Uniform lower bound on `∫_{u_-}^{u_+} T^{-1/2} du` away from soft edges -/

private lemma inv_sqrt_unif_lower {G : SymbolFamily Par} {K : Set Par}
    (hK : IsCompact K) (hH : HypOn G K) (hD0 : DM G K 0) {δ1 δ2 : ℝ} (hδ1 : 0 < δ1) (hδ2 : 0 < δ2) :
    ∃ c_mid : ℝ, 0 < c_mid ∧ ∀ μ ∈ K, ∀ X ∈ Icc (G.bandLo μ + δ1) (G.bandHi μ - δ2),
      c_mid ≤ ∫ u in (G.uMinus μ X)..(G.uPlus μ X),
        1 / Real.sqrt (Tfun G.L (G.G 0 μ) (G.B 0 μ) X u) := by
  have hL : 0 < G.L := G.L_pos
  have hcore := coreReg_of_DM hK hD0
  have hhi_cont : ContinuousOn G.bandHi K := continuousOn_iff_continuous_domRestrict.mpr hcore.contBandHi
  have hD0n : DM (negFamily G) K 0 := by
    refine ⟨fun j hj => ?_, ?_⟩
    · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      have h0 := hD0.reg 0 le_rfl
      have hneg := principalReg_neg h0
      exact ⟨hneg.1, hneg.2⟩
    · obtain ⟨C, hC⟩ := hD0.rem
      refine ⟨C, fun μ hμ N s hs => ⟨(hC μ hμ N s hs).1, ?_⟩⟩
      have h2 := (hC μ hμ N s hs).2
      have heq : (negFamily G).Bh μ ((negFamily G).step N) s -
          ∑ j ∈ Finset.range 1, (negFamily G).step N ^ j * (negFamily G).B j μ s =
          -(G.Bh μ (G.step N) s - ∑ j ∈ Finset.range 1, G.step N ^ j * G.B j μ s) := by
        have hs' : (negFamily G).step N = G.step N := rfl
        rw [hs']; simp [negFamily]; ring
      rw [heq, abs_neg]; exact h2
  have hlo_cont : ContinuousOn G.bandLo K := by
    have hc : ContinuousOn (negFamily G).bandHi K :=
      continuousOn_iff_continuous_domRestrict.mpr (coreReg_of_DM hK hD0n).contBandHi
    refine hc.neg.congr fun μ _ => ?_
    dsimp only [Pi.neg_apply]
    rw [negFamily_bandHi', neg_neg]
  have hG0_cont : ContinuousOn (fun p : Par × ℝ => G.G 0 p.1 p.2) (K ×ˢ Icc 0 G.L) := by
    simpa only [iteratedDerivWithin_zero] using (hD0.reg 0 le_rfl).1.2 0 (Nat.zero_le _)
  have hB0_cont : ContinuousOn (fun p : Par × ℝ => G.B 0 p.1 p.2) (K ×ˢ Icc 0 G.L) := by
    simpa only [iteratedDerivWithin_zero] using (hD0.reg 0 le_rfl).2.2 0 (Nat.zero_le _)
  -- Uniform upper bound `M_E > 0` on `4 E_0(u)` over `K × [0, L]`
  have hE0_cont : ContinuousOn (fun p : Par × ℝ => 4 * E0 G.L (G.G 0 p.1) p.2) (K ×ˢ Icc 0 G.L) := by
    have h1 : ContinuousOn (fun p : Par × ℝ => 4 * (p.2 * (G.L - p.2))) (K ×ˢ Icc 0 G.L) := by fun_prop
    exact (h1.mul hG0_cont).congr fun p _ => by dsimp only [Pi.mul_apply]; unfold E0; ring
  obtain ⟨ME0, hME0⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := G.L))).exists_bound_of_continuousOn hE0_cont
  set ME : ℝ := max ME0 1
  have hME_pos : 0 < ME := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hT_le : ∀ μ ∈ K, ∀ X, ∀ u ∈ Icc 0 G.L, Tfun G.L (G.G 0 μ) (G.B 0 μ) X u ≤ ME := by
    intro μ hμ X u hu
    have h1 : |4 * E0 G.L (G.G 0 μ) u| ≤ ME0 := by
      simpa only [Real.norm_eq_abs] using hME0 (μ, u) ⟨hμ, hu⟩
    have h2 : 4 * E0 G.L (G.G 0 μ) u ≤ ME := (le_abs_self _).trans (h1.trans (le_max_left _ _))
    unfold Tfun
    nlinarith [sq_nonneg (X - G.B 0 μ u)]
  -- Compactness of `K_mid = {(μ, X) | μ ∈ K, X ∈ [bandLo μ + δ1, bandHi μ - δ2]}`
  set Kmid : Set (Par × ℝ) := {p | p.1 ∈ K ∧ p.2 ∈ Icc (G.bandLo p.1 + δ1) (G.bandHi p.1 - δ2)}
  rcases Kmid.eq_empty_or_nonempty with hEmp | hKne
  · refine ⟨1, one_pos, fun μ hμ X hX => ?_⟩
    exact False.elim (by
      have : (μ, X) ∈ Kmid := ⟨hμ, hX⟩
      rw [hEmp] at this; exact this)
  have hK_ne : K.Nonempty := let ⟨p, hp⟩ := hKne; ⟨p.1, hp.1⟩
  obtain ⟨Blo, hBlo⟩ := hK.exists_bound_of_continuousOn hlo_cont
  obtain ⟨Bhi, hBhi⟩ := hK.exists_bound_of_continuousOn hhi_cont
  set B : ℝ := max (max Blo Bhi) 0 + δ1 + δ2 + 1
  have hKmid_sub : Kmid ⊆ K ×ˢ Icc (-B) B := by
    rintro ⟨μ, X⟩ ⟨hμ, hX1, hX2⟩
    have h1 : |G.bandLo μ| ≤ Blo := by simpa only [Real.norm_eq_abs] using hBlo μ hμ
    have h2 : |G.bandHi μ| ≤ Bhi := by simpa only [Real.norm_eq_abs] using hBhi μ hμ
    have h3 := abs_le.mp h1
    have h4 := abs_le.mp h2
    have hB1 : Blo ≤ max (max Blo Bhi) 0 := (le_max_left _ _).trans (le_max_left _ _)
    have hB2 : Bhi ≤ max (max Blo Bhi) 0 := (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨hμ, by linarith, by linarith⟩
  have hKmid_comp : IsCompact Kmid := by
    have : CompactSpace ↥(K ×ˢ Icc (-B) B) := isCompact_iff_compactSpace.mp (hK.prod isCompact_Icc)
    have hclosed : IsClosed {p : ↥(K ×ˢ Icc (-B) B) |
        G.bandLo p.1.1 + δ1 ≤ p.1.2 ∧ p.1.2 ≤ G.bandHi p.1.1 - δ2} := by
      have hc1 : Continuous (fun p : ↥(K ×ˢ Icc (-B) B) => G.bandLo p.1.1 + δ1) :=
        ((hlo_cont.comp (continuousOn_fst (s := K ×ˢ Icc (-B) B)) (fun _ hp => hp.1)).domRestrict).add continuous_const
      have hc2 : Continuous (fun p : ↥(K ×ˢ Icc (-B) B) => G.bandHi p.1.1 - δ2) :=
        ((hhi_cont.comp (continuousOn_fst (s := K ×ˢ Icc (-B) B)) (fun _ hp => hp.1)).domRestrict).sub continuous_const
      have hcx : Continuous (fun p : ↥(K ×ˢ Icc (-B) B) => p.1.2) :=
        continuous_snd.comp continuous_subtype_val
      exact (isClosed_le hc1 hcx).inter (isClosed_le hcx hc2)
    have himg : Subtype.val '' {p : ↥(K ×ˢ Icc (-B) B) |
        G.bandLo p.1.1 + δ1 ≤ p.1.2 ∧ p.1.2 ≤ G.bandHi p.1.1 - δ2} = Kmid := by
      ext ⟨μ, X⟩
      constructor
      · rintro ⟨⟨⟨μ', X'⟩, ⟨hμ', _⟩⟩, ⟨h1, h2⟩, hEq⟩
        cases hEq
        exact ⟨hμ', h1, h2⟩
      · intro h
        exact ⟨⟨(μ, X), hKmid_sub h⟩, h.2, rfl⟩
    rw [← himg]
    exact (hclosed.isCompact).image continuous_subtype_val
  -- Local positive lower bound at each point `p0 ∈ Kmid`
  have hT_cont : ContinuousOn (fun q : (Par × ℝ) × ℝ => Tfun G.L (G.G 0 q.1.1) (G.B 0 q.1.1) q.1.2 q.2)
      ((K ×ˢ (univ : Set ℝ)) ×ˢ Icc 0 G.L) := by
    have hE : ContinuousOn (fun q : (Par × ℝ) × ℝ => 4 * E0 G.L (G.G 0 q.1.1) q.2)
        ((K ×ˢ (univ : Set ℝ)) ×ˢ Icc 0 G.L) :=
      hE0_cont.comp (by fun_prop : ContinuousOn (fun q : (Par × ℝ) × ℝ => (q.1.1, q.2)) _)
        (fun q hq => ⟨hq.1.1, hq.2⟩)
    have hB : ContinuousOn (fun q : (Par × ℝ) × ℝ => G.B 0 q.1.1 q.2)
        ((K ×ˢ (univ : Set ℝ)) ×ˢ Icc 0 G.L) :=
      hB0_cont.comp (by fun_prop : ContinuousOn (fun q : (Par × ℝ) × ℝ => (q.1.1, q.2)) _)
        (fun q hq => ⟨hq.1.1, hq.2⟩)
    have hX : ContinuousOn (fun q : (Par × ℝ) × ℝ => q.1.2) ((K ×ˢ (univ : Set ℝ)) ×ˢ Icc 0 G.L) := by
      fun_prop
    exact hE.sub ((hX.sub hB).pow 2)
  have hR2 : PrincipalReg G K 2 := principalReg_mono (principalReg11_of_dm0 hD0) (by norm_num)
  obtain ⟨gstar, hHg⟩ := hH
  have hloc : ∀ p0 ∈ Kmid, ∃ U : Set (Par × ℝ), IsOpen U ∧ p0 ∈ U ∧ ∃ c : ℝ, 0 < c ∧
      ∀ p ∈ U ∩ Kmid, c ≤ ∫ u in (G.uMinus p.1 p.2)..(G.uPlus p.1 p.2),
        1 / Real.sqrt (Tfun G.L (G.G 0 p.1) (G.B 0 p.1) p.2 u) := by
    intro ⟨μ0, X0⟩ hp0
    have hX0_open : G.bandLo μ0 < X0 ∧ X0 < G.bandHi μ0 :=
      ⟨by linarith [hp0.2.1], by linarith [hp0.2.2]⟩
    obtain ⟨a0, b0, ha0, hab0, hb0, -, -, -, -, -, hTpos, -, -⟩ :=
      base_data hL (hHg μ0 hp0.1) (hR2.1.1 μ0 hp0.1) (hR2.2.1 μ0 hp0.1) hX0_open.1 hX0_open.2
    set u_mid : ℝ := (a0 + b0) / 2
    set r : ℝ := (b0 - a0) / 4
    have hr_pos : 0 < r := by positivity
    have hsub_ab : Icc (u_mid - r) (u_mid + r) ⊆ Ioo a0 b0 := fun u hu => by
      dsimp only [u_mid, r] at hu; constructor <;> linarith [hu.1, hu.2]
    have hsub_0L : Icc (u_mid - r) (u_mid + r) ⊆ Icc 0 G.L := fun u hu =>
      ⟨by linarith [(hsub_ab hu).1, ha0], by linarith [(hsub_ab hu).2, hb0]⟩
    -- `T > 0` on `Icc (u_mid - r) (u_mid + r)` at `(μ0, X0)`, hence on an open neighbourhood `U`
    have hpt : ∀ u ∈ Icc (u_mid - r) (u_mid + r),
        ∀ᶠ q in 𝓝[(K ×ˢ (univ : Set ℝ)) ×ˢ Icc 0 G.L] ((μ0, X0), u),
          0 < Tfun G.L (G.G 0 q.1.1) (G.B 0 q.1.1) q.1.2 q.2 := fun u hu =>
      (hT_cont ((μ0, X0), u) ⟨⟨hp0.1, mem_univ _⟩, hsub_0L hu⟩).eventually
        (eventually_gt_nhds (hTpos u (hsub_ab hu)))
    have hev_all : ∀ᶠ p in 𝓝[K ×ˢ (univ : Set ℝ)] (μ0, X0),
        ∀ u ∈ Icc (u_mid - r) (u_mid + r), 0 < Tfun G.L (G.G 0 p.1) (G.B 0 p.1) p.2 u := by
      have h1 : ∀ u ∈ Icc (u_mid - r) (u_mid + r),
          ∃ W : Set (Par × ℝ), IsOpen W ∧ (μ0, X0) ∈ W ∧
          ∃ V : Set ℝ, IsOpen V ∧ u ∈ V ∧
          ∀ p ∈ W, p.1 ∈ K → ∀ v ∈ V, v ∈ Icc 0 G.L → 0 < Tfun G.L (G.G 0 p.1) (G.B 0 p.1) p.2 v := by
        intro u hu
        have hptu := hpt u hu
        rw [eventually_nhdsWithin_iff, nhds_prod_eq, Filter.eventually_prod_iff] at hptu
        obtain ⟨P1, hP1, P2, hP2, hP⟩ := hptu
        obtain ⟨W, hW_sub, hWo, hW0⟩ := mem_nhds_iff.mp hP1
        obtain ⟨V, hV_sub, hVo, hVu⟩ := mem_nhds_iff.mp hP2
        exact ⟨W, hWo, hW0, V, hVo, hVu, fun p hp hpK v hv hv0L =>
          hP (hW_sub hp) (hV_sub hv) ⟨⟨hpK, mem_univ _⟩, hv0L⟩⟩
      choose W hWo hW0 V hVo hVu hWV using h1
      obtain ⟨s, hs⟩ := (isCompact_Icc (a := u_mid - r) (b := u_mid + r)).elim_finite_subcover
        (fun u : ↥(Icc (u_mid - r) (u_mid + r)) => V u.1 u.2)
        (fun u => hVo u.1 u.2)
        (fun u hu => mem_iUnion.mpr ⟨⟨u, hu⟩, hVu u hu⟩)
      set Wtot : Set (Par × ℝ) := ⋂ u ∈ s, W u.1 u.2
      have hWtot_open : IsOpen Wtot := isOpen_biInter_finset fun u _ => hWo u.1 u.2
      have hWtot_mem : (μ0, X0) ∈ Wtot := mem_iInter₂.mpr fun u _ => hW0 u.1 u.2
      refine mem_nhdsWithin.mpr ⟨Wtot, hWtot_open, hWtot_mem, fun p ⟨hpW, hpK, _⟩ u hu => ?_⟩
      obtain ⟨v, hv_s, huV⟩ := mem_iUnion₂.mp (hs hu)
      exact hWV v.1 v.2 p (mem_iInter₂.mp hpW v hv_s) hpK u huV (hsub_0L hu)
    obtain ⟨U, hUo, hU0, hU_sub⟩ := mem_nhdsWithin.mp hev_all
    refine ⟨U, hUo, hU0, 2 * r / Real.sqrt ME, by positivity, fun ⟨μ, X⟩ ⟨hpU, hpM⟩ => ?_⟩
    have hTpos_p : ∀ u ∈ Icc (u_mid - r) (u_mid + r), 0 < Tfun G.L (G.G 0 μ) (G.B 0 μ) X u :=
      hU_sub ⟨hpU, hpM.1, mem_univ _⟩
    have hX_open : G.bandLo μ < X ∧ X < G.bandHi μ :=
      ⟨by linarith [hpM.2.1], by linarith [hpM.2.2]⟩
    obtain ⟨a, b, ha, hab, hb, ha_eq, hb_eq, -, -, hTneg, -, -, -⟩ :=
      base_data hL (hHg μ hpM.1) (hR2.1.1 μ hpM.1) (hR2.2.1 μ hpM.1) hX_open.1 hX_open.2
    have hsub_ab_p : Icc (u_mid - r) (u_mid + r) ⊆ Icc a b := by
      intro u hu
      by_contra hnot
      have hlt := hTneg u (hsub_0L hu) hnot
      have hgt := hTpos_p u hu
      unfold Tfun at hgt
      linarith
    have hint_ab : IntervalIntegrable (fun u => 1 / Real.sqrt (Tfun G.L (G.G 0 μ) (G.B 0 μ) X u))
        volume a b := by
      have h := intervalIntegrable_inv_sqrtT hL (hHg μ hpM.1) (hR2.1.1 μ hpM.1) (hR2.2.1 μ hpM.1)
        hX_open.1 hX_open.2 (q := fun _ => (1 : ℝ)) continuousOn_const
      simpa only [← ha_eq, ← hb_eq] using h.2
    have h_a_le : a ≤ u_mid - r := (hsub_ab_p ⟨le_rfl, by linarith⟩).1
    have h_b_ge : u_mid + r ≤ b := (hsub_ab_p ⟨by linarith, le_rfl⟩).2
    have h_ur_le : u_mid - r ≤ u_mid + r := by linarith
    have hint_sub : IntervalIntegrable (fun u => 1 / Real.sqrt (Tfun G.L (G.G 0 μ) (G.B 0 μ) X u))
        volume (u_mid - r) (u_mid + r) :=
      hint_ab.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hab.le]; exact ⟨h_a_le, by linarith⟩)
        (by rw [uIcc_of_le hab.le]; exact ⟨by linarith, h_b_ge⟩))
    have hmono1 : ∫ u in (u_mid - r)..(u_mid + r), 1 / Real.sqrt (Tfun G.L (G.G 0 μ) (G.B 0 μ) X u) ≤
        ∫ u in a..b, 1 / Real.sqrt (Tfun G.L (G.G 0 μ) (G.B 0 μ) X u) := by
      rw [intervalIntegral.integral_of_le h_ur_le, intervalIntegral.integral_of_le hab.le]
      exact setIntegral_mono_set
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le |>.mp hint_ab)
        (Eventually.of_forall fun u => by positivity)
        (ae_of_all _ fun u hu => Ioc_subset_Ioc h_a_le h_b_ge hu)
    have hmono2 : 2 * r / Real.sqrt ME ≤
        ∫ u in (u_mid - r)..(u_mid + r), 1 / Real.sqrt (Tfun G.L (G.G 0 μ) (G.B 0 μ) X u) := by
      have hconst : ∫ _ in (u_mid - r)..(u_mid + r), (1 / Real.sqrt ME) = 2 * r / Real.sqrt ME := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on h_ur_le intervalIntegrable_const hint_sub fun u hu => ?_
      have hpos : 0 < Real.sqrt (Tfun G.L (G.G 0 μ) (G.B 0 μ) X u) := Real.sqrt_pos.mpr (hTpos_p u hu)
      have hle : Real.sqrt (Tfun G.L (G.G 0 μ) (G.B 0 μ) X u) ≤ Real.sqrt ME :=
        Real.sqrt_le_sqrt (hT_le μ hpM.1 X u (hsub_0L hu))
      exact one_div_le_one_div_of_le hpos hle
    have ha_eq' : a = G.uMinus μ X := ha_eq
    have hb_eq' : b = G.uPlus μ X := hb_eq
    rw [← ha_eq', ← hb_eq']
    exact hmono2.trans hmono1
  choose U hUo hU0 c hc hUc using hloc
  obtain ⟨s, hs⟩ := hKmid_comp.elim_finite_subcover (fun p : ↥Kmid => U p.1 p.2)
    (fun p => hUo p.1 p.2) (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hU0 p hp⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨p0, hp0⟩ := hKne
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hs hp0)
    exact ⟨i, hi⟩
  set c_mid : ℝ := s.inf' hs_ne (fun p => c p.1 p.2)
  have hc_mid_pos : 0 < c_mid := (Finset.lt_inf'_iff hs_ne).mpr fun p _ => hc p.1 p.2
  refine ⟨c_mid, hc_mid_pos, fun μ hμ X hX => ?_⟩
  obtain ⟨i, hi, hmem⟩ := mem_iUnion₂.mp (hs (show (μ, X) ∈ Kmid from ⟨hμ, hX⟩))
  exact (Finset.inf'_le (fun p => c p.1 p.2) hi).trans (hUc i.1 i.2 (μ, X) ⟨hmem, hμ, hX⟩)

/-! ### Unconditional `BandSlope` and `cor:eigen` (b)–(d) -/

/-- **Unconditional `BandSlope G K S`** (`-S_0' ≥ 2 c_0 > 0` uniformly on the closed band) from
`IsCompact K`, `HypOn G K`, and `DM G K 0` alone (no chart or phase inputs, no `RegularSpace`). -/
theorem bandSlope_unconditional {G : SymbolFamily Par} {K : Set Par} {M : ℕ}
    (hK : IsCompact K) (hH : HypOn G K) (hD0 : DM G K 0)
    {S : ℕ → Par → ℝ → ℝ} {δ Cn : ℝ} (hδ : 0 < δ)
    (hS : SmoothExt G K M S δ Cn) (hA : ActionFormula G K S) :
    BandSlope G K S := by
  have hR11 : PrincipalReg G K 11 := principalReg11_of_dm0 hD0
  have hR2 : PrincipalReg G K 2 := principalReg_mono hR11 (by norm_num)
  obtain ⟨ucU, ηU, hηU, hucU, hucηU⟩ := exists_uc_η_of_hyp' hK hH hR2
  obtain ⟨Du⟩ := softPCCoordC6_of_reg G hK hH hR11 hηU ucU hucU hucηU
  have hHn : HypOn (negFamily G) K := hypOn_neg hH
  have hR11n : PrincipalReg (negFamily G) K 11 := principalReg_neg hR11
  have hR2n : PrincipalReg (negFamily G) K 2 := principalReg_mono hR11n (by norm_num)
  obtain ⟨ucL, ηL, hηL, hucL, hucηL⟩ := exists_uc_η_of_hyp' hK hHn hR2n
  obtain ⟨Dl⟩ := softPCCoordC6_of_reg (negFamily G) hK hHn hR11n hηL ucL hucL hucηL
  obtain ⟨c_mid, hc_mid_pos, hmid⟩ :=
    inv_sqrt_unif_lower hK hH hD0 (half_pos Dl.hδ0) (half_pos Du.hδ0)
  set c0 : ℝ := min (min (Real.pi * Du.cmu0) (Real.pi * Dl.cmu0)) c_mid
  have hc0_pos : 0 < c0 :=
    lt_min (lt_min (mul_pos Real.pi_pos Du.hcmu0) (mul_pos Real.pi_pos Dl.hcmu0)) hc_mid_pos
  refine ⟨c0 / 2, half_pos hc0_pos, fun μ hμ X hX => ?_⟩
  have hlt : G.bandLo μ < G.bandHi μ := bandLo_lt_bandHi G K 0 hH hD0 μ hμ
  -- First establish `deriv (S 0 μ) Y ≤ -c0` on the open band `Ioo (G.bandLo μ) (G.bandHi μ)`
  have hopen : ∀ Y ∈ Ioo (G.bandLo μ) (G.bandHi μ), deriv (S 0 μ) Y ≤ -c0 := by
    intro Y hY
    by_cases hhi : G.bandHi μ - Du.δ0 / 2 < Y
    · -- Upper soft collar: `S 0 μ = π * Du.mu0 μ (bandHi μ - ·)` near `Y`
      have hnh : Ioo (max (G.bandHi μ - Du.δ0) (G.bandLo μ)) (G.bandHi μ) ∈ 𝓝 Y :=
        Ioo_mem_nhds (max_lt (by linarith [Du.hδ0]) hY.1) hY.2
      have hev : S 0 μ =ᶠ[𝓝 Y] fun X' => Real.pi * Du.mu0 μ (G.bandHi μ - X') := by
        filter_upwards [hnh] with y hy
        have hyb : y ∈ Icc (G.bandLo μ) (G.bandHi μ) :=
          ⟨(le_max_right _ _).trans hy.1.le, hy.2.le⟩
        rw [hA μ hμ y hyb]
        exact (Du.mu0_S0 μ hμ y hy.2.le (by linarith [(le_max_left _ _).trans hy.1.le])).symm
      rw [hev.deriv_eq]
      have hd : Differentiable ℝ (Du.mu0 μ) := (Du.mu0_deriv μ hμ).1.differentiable (by norm_num)
      have h1 : HasDerivAt (fun X' : ℝ => G.bandHi μ - X') (-1) Y := by
        simpa using (hasDerivAt_id Y).const_sub (G.bandHi μ)
      have h2 := ((hd (G.bandHi μ - Y)).hasDerivAt.comp Y h1).const_mul Real.pi
      have heq : (fun X' => Real.pi * Du.mu0 μ (G.bandHi μ - X')) =
          fun X' => Real.pi * (Du.mu0 μ ∘ fun X'' : ℝ => G.bandHi μ - X'') X' := rfl
      rw [heq, h2.deriv]
      have hα : |G.bandHi μ - Y| ≤ Du.δ0 := by
        rw [abs_le]; constructor <;> linarith [hY.2, Du.hδ0]
      have hsl := (Du.mu0_slope μ hμ _ hα).1
      have hc0_le : c0 ≤ Real.pi * Du.cmu0 := (min_le_left _ _).trans (min_le_left _ _)
      nlinarith [Real.pi_pos]
    · by_cases hlo : Y < G.bandLo μ + Dl.δ0 / 2
      · -- Lower soft collar: `S 0 μ = π L - π * Dl.mu0 μ (· - bandLo μ)` near `Y`
        have hnh : Ioo (G.bandLo μ) (min (G.bandLo μ + Dl.δ0) (G.bandHi μ)) ∈ 𝓝 Y :=
          Ioo_mem_nhds hY.1 (lt_min (by linarith [Dl.hδ0]) hY.2)
        have hneg_hi : (negFamily G).bandHi μ = -G.bandLo μ := negFamily_bandHi' G μ
        have hev : S 0 μ =ᶠ[𝓝 Y] fun X' => Real.pi * G.L - Real.pi * Dl.mu0 μ (X' - G.bandLo μ) := by
          filter_upwards [hnh] with y hy
          have hyb : y ∈ Icc (G.bandLo μ) (G.bandHi μ) :=
            ⟨hy.1.le, hy.2.le.trans (min_le_right _ _)⟩
          rw [hA μ hμ y hyb]
          have hneg_act := actionS0_neg_of_hyp G K hH hD0 hμ (-y)
          rw [neg_neg] at hneg_act
          have h1 : -y ≤ (negFamily G).bandHi μ := by rw [hneg_hi]; linarith [hy.1]
          have h2 : (negFamily G).bandHi μ - (-y) ≤ Dl.δ0 := by
            rw [hneg_hi]; linarith [hy.2.le.trans (min_le_left _ _)]
          have h3 := Dl.mu0_S0 μ hμ (-y) h1 h2
          have h4 : (negFamily G).bandHi μ - (-y) = y - G.bandLo μ := by rw [hneg_hi]; ring
          rw [h4] at h3
          have hact : actionS0 (negFamily G) μ (-y) = Real.pi * Dl.mu0 μ (y - G.bandLo μ) := h3.symm
          linarith
        rw [hev.deriv_eq]
        have hd : Differentiable ℝ (Dl.mu0 μ) := (Dl.mu0_deriv μ hμ).1.differentiable (by norm_num)
        have h1 : HasDerivAt (fun X' : ℝ => X' - G.bandLo μ) 1 Y := by
          simpa using (hasDerivAt_id Y).sub_const (G.bandLo μ)
        have h2 := (((hd (Y - G.bandLo μ)).hasDerivAt.comp Y h1).const_mul Real.pi).const_sub (Real.pi * G.L)
        have heq : (fun X' => Real.pi * G.L - Real.pi * Dl.mu0 μ (X' - G.bandLo μ)) =
            fun X' => Real.pi * G.L - Real.pi * (Dl.mu0 μ ∘ fun X'' : ℝ => X'' - G.bandLo μ) X' := rfl
        rw [heq, h2.deriv]
        have hα : |Y - G.bandLo μ| ≤ Dl.δ0 := by
          rw [abs_le]; constructor <;> linarith [hY.1, Dl.hδ0]
        have hsl := (Dl.mu0_slope μ hμ _ hα).1
        have hc0_le : c0 ≤ Real.pi * Dl.cmu0 := (min_le_left _ _).trans (min_le_right _ _)
        nlinarith [Real.pi_pos]
      · -- Interior band: `-deriv (S 0 μ) Y = ∫_{u_-}^{u_+} T^{-1/2} du ≥ c_mid`
        push Not at hhi hlo
        have hderiv_eq : deriv (S 0 μ) Y =
            -(∫ u in (G.uMinus μ Y)..(G.uPlus μ Y), 1 / Real.sqrt (Tfun G.L (G.G 0 μ) (G.B 0 μ) Y u)) := by
          have h1 := actionS0_hasDerivAt G K hH hD0 hμ hY
          have hnh : Ioo (G.bandLo μ) (G.bandHi μ) ∈ 𝓝 Y := Ioo_mem_nhds hY.1 hY.2
          have hev : S 0 μ =ᶠ[𝓝 Y] actionS0 G μ := by
            filter_upwards [hnh] with y hy
            exact hA μ hμ y ⟨hy.1.le, hy.2.le⟩
          rw [hev.deriv_eq, h1.1.deriv]
        rw [hderiv_eq]
        have hbd := hmid μ hμ Y ⟨hlo, hhi⟩
        have hc0_le : c0 ≤ c_mid := min_le_right _ _
        linarith
  -- Pass from `Ioo` to `Icc` by continuity of `deriv (S 0 μ)`
  have hSm1 : ContDiffOn ℝ 1 (S 0 μ) (Icc (G.bandLo μ - δ) (G.bandHi μ + δ)) :=
    (hS μ hμ 0 (Nat.zero_le M)).1.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le M))
  have hAB : G.bandLo μ - δ < G.bandHi μ + δ := by linarith
  have hcont : ContinuousOn (deriv (S 0 μ)) (Ioo (G.bandLo μ - δ) (G.bandHi μ + δ)) :=
    (hSm1.continuousOn_derivWithin (uniqueDiffOn_Icc hAB) le_rfl).mono Ioo_subset_Icc_self |>.congr
      (fun x hx => (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm)
  have hX' : X ∈ closure (Ioo (G.bandLo μ) (G.bandHi μ)) := by rw [closure_Ioo hlt.ne]; exact hX
  have key := ContinuousWithinAt.closure_le (f := deriv (S 0 μ)) (g := fun _ => -c0)
    (s := Ioo (G.bandLo μ) (G.bandHi μ)) hX'
    ((hcont X ⟨by linarith [hX.1], by linarith [hX.2]⟩).mono
      (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩))
    continuousWithinAt_const hopen
  linarith

/-- **Unconditional `cor:eigen` (b)** (`CorEigenInverse G K M`, for all `M : ℕ`): no chart or
phase premises beyond the statement's own (`1 ≤ M`, `IsCompact K`, `HypOn G K`, `DM G K M`). -/
theorem corEigenInverse_m2 (G : SymbolFamily Par) (K : Set Par) (M : ℕ) :
    CorEigenInverse G K M := by
  intro hM1 hK hH hD S δ Cn hM C hδ hS hR hA
  have hD0 : DM G K 0 := dm_zero_of_dm G K M hK hD
  exact corEigenInverse_of_slope hK hH hD hM1 hδ hS hR hA (bandSlope_unconditional hK hH hD0 hδ hS hA)

/-- **Unconditional `cor:eigen` (c), first part** (`CorEigenGap1 G K`): no chart or phase premises
beyond the statement's own (`IsCompact K`, `HypOn G K`, `DM G K 1`). -/
theorem corEigenGap1_m2 (G : SymbolFamily Par) (K : Set Par) :
    CorEigenGap1 G K := by
  intro hK hH hD S δ Cn hM C hδ hS hR hA x0 hx0
  have hD0 : DM G K 0 := dm_zero_of_dm G K 1 hK hD
  exact corEigenGap1_of_slope hK hH hD hδ hS hR hA (bandSlope_unconditional hK hH hD0 hδ hS hA) x0 hx0

/-- **Unconditional `cor:eigen` (c), general order** (`CorEigenGapM G K M`, for all `M : ℕ`). -/
theorem corEigenGapM_m2 (G : SymbolFamily Par) (K : Set Par) (M : ℕ) :
    CorEigenGapM G K M :=
  corEigenGapM G K M

/-- **Unconditional `cor:eigen` (d)** (`CorEigenCount G K`): no chart or phase premises beyond the
statement's own (`IsCompact K`, `HypOn G K`, `DM G K 0`). -/
theorem corEigenCount_m2 (G : SymbolFamily Par) (K : Set Par) :
    CorEigenCount G K := by
  intro hK hH hD S δ Cn hM C hδ hS hR hA
  exact corEigenCount_of_slope G K hK hH hD S δ Cn hM C hδ hS hR hA
    (bandSlope_unconditional hK hH hD hδ hS hA)

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bandSlope_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bandSlope_unconditional

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.corEigenInverse_m2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.corEigenInverse_m2

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.corEigenGap1_m2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.corEigenGap1_m2

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.corEigenCount_m2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.corEigenCount_m2

end FormalResearch.JacobiEigenvectors.TheoremA

end
