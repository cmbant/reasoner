module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkTurn
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkOsc

/-!
# Paper J, WP3b (part 2): forbidden away-from-turn bulk Weber–Langer coordinate

Split from `WeberCoordBulk.lean`. Contains section 3: the forbidden side `u ≤ u_- - x0 / 2`,
including the desingularised forbidden model `Ftilde` monotonicity, the forbidden action
`bulkForbAtilde`, the extension `Zext` and the regularity lemma `bulk_forb_away_reg`. Imported by
`WeberCoordBulk.lean`, which holds the headline `exists_bulk_weber_coord`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

section BulkForb

variable {Par : Type*} [TopologicalSpace Par]

/-! ### 3. Away from the turning point: forbidden side `u ≤ u_- - x0 / 2` -/

/-- Helper: `Ftilde u z` is strictly increasing in `z` on `{ z | 0 < z ∧ 4 * u < z ^ 2 }`. -/
private lemma Ftilde_strictMonoOn {u a b : ℝ} (ha0 : 0 < a) (h4a : 4 * u < a ^ 2) (_hab : a ≤ b) :
    StrictMonoOn (Ftilde u) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) ?_ ?_
  · refine Ftilde_contDiffOn3.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) ?_
    intro z hz
    have hz_pos : 0 < z := lt_of_lt_of_le ha0 hz.1
    exact ⟨hz_pos, by dsimp only [id]; nlinarith only [h4a, hz.1, ha0]⟩
  · intro z hz
    rw [interior_Icc] at hz
    have hz_pos : 0 < z := lt_of_lt_of_le ha0 hz.1.le
    have h4z : 4 * u < z ^ 2 := by nlinarith only [h4a, hz.1, ha0]
    rw [(hasDerivAt_Ftilde_z hz_pos h4z).deriv]
    have : 0 < z ^ 2 - 4 * u := sub_pos.mpr h4z
    positivity

/-- Helper definitions for the forbidden away-from-turn region. -/
private def bulkForbQ (F : SymbolFamily Par) (p : Par × ℝ) (u : ℝ) : ℝ :=
  bulkEps F p.1 p.2 * bulkQExt F p.1 p.2 u

private def bulkForbG (F : SymbolFamily Par) (p : Par × ℝ) (s : ℝ) : ℝ :=
  Real.log (bulkForbQ F p s + Real.sqrt (bulkForbQ F p s ^ 2 - 4 * s)) - Real.log 2

private def bulkForbAtilde (F : SymbolFamily Par) (x0 : ℝ) (p : Par × ℝ) (u : ℝ) : ℝ :=
  let uc := F.uMinus p.1 p.2 - x0 / 3
  Fmod uc (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 uc) -
    (1 / 2) * (uc * Real.log uc) +
    (1 / 2) * (uc - u) + ∫ s in u..uc, bulkForbG F p s

set_option maxHeartbeats 400000 in
/-- Steps 1–4 of the forbidden away-from-turn analysis: sign continuity, uniform extension margin
`εL > 0` past `u = 0`, joint continuity of `bulkForbAtilde`, and the exact identity
`Ftilde u (bulkEps * bulkWeberY u) = bulkForbAtilde F x0 p u` on `Icc 0 (u_- - x0 / 3)`. -/
private lemma bulk_forb_Atilde_setup {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ x0 : ℝ}
    {η : Par × ℝ → ℝ → ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hx0_pos : 0 < x0)
    (hglue : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), |u - F.uMinus μ X| < x0 →
      bulkWeberY F μ X u = 2 * bulkRho F μ X + (u - F.uMinus μ X) * η (μ, X) (u - F.uMinus μ X))
    (hη_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => η q.1 q.2) ((K ×ˢ Icc Jlo Jhi) ×ˢ Ioo (-x0) x0)) :
    let P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi
    let P_forb : Set (Par × ℝ) := {p | p ∈ P ∧ x0 / 2 ≤ F.uMinus p.1 p.2}
    let a : ℝ := -((c + σ) / 16)
    ∃ εL : ℝ, 0 < εL ∧ εL ≤ (c + σ) / 32 ∧
      (∀ p ∈ P_forb, bulkEps F p.1 p.2 = 1 ∨ bulkEps F p.1 p.2 = -1) ∧
      ContinuousOn (fun p : Par × ℝ => bulkEps F p.1 p.2) P_forb ∧
      ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkForbQ F q.1 q.2) (P_forb ×ˢ Icc a (c + σ)) ∧
      (∀ p ∈ P_forb, ∀ u ∈ Icc (-εL) (F.uMinus p.1 p.2 - x0 / 3),
        0 < bulkForbQ F p u ∧ 4 * u < bulkForbQ F p u ^ 2) ∧
      ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkForbAtilde F x0 q.1 q.2)
        {q | q ∈ P_forb ×ˢ Icc (-εL) (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3} ∧
      (∀ p ∈ P_forb, ∀ u ∈ Icc 0 (F.uMinus p.1 p.2 - x0 / 3),
        Ftilde u (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) = bulkForbAtilde F x0 p u) := by
  intro P P_forb a
  have hP_comp : IsCompact P := hK.prod isCompact_Icc
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have hctop_pos : 0 < c + σ := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hum_c : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) P :=
    bulk_uMinus_continuousOn hhyp hreg2 hband hgeom hoverlap
  have hPforb_comp : IsCompact P_forb := by
    have : CompactSpace ↑P := isCompact_iff_compactSpace.mp hP_comp
    have hcl : IsClosed {p : ↑P | x0 / 2 ≤ F.uMinus p.1.1 p.1.2} :=
      isClosed_le continuous_const hum_c.domRestrict
    have heq : P_forb = Subtype.val '' {p : ↑P | x0 / 2 ≤ F.uMinus p.1.1 p.1.2} := by
      ext p; simp only [P_forb, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]; tauto
    rw [heq]; exact hcl.isCompact.image continuous_subtype_val
  -- Step 1: On `P_forb`, `bulkEps F p.1 p.2` is `±1` and continuous (locally constant since `X ≠ B_0(0)`!)
  have hε_pm : ∀ p ∈ P_forb, bulkEps F p.1 p.2 = 1 ∨ bulkEps F p.1 p.2 = -1 := by
    intro p hp
    have hum_pos : 0 < F.uMinus p.1 p.2 := by linarith [hp.2]
    have hXne := (bulk_forb_sign hhyp hreg hband hgeom hoverlap hp.1.1 hp.1.2 hum_pos).1
    unfold bulkEps
    rcases lt_or_gt_of_ne hXne with hneg | hpos
    · right; rw [sign_neg (sub_neg.mpr hneg)]; norm_num
    · left; rw [sign_pos (sub_pos.mpr hpos)]; norm_num
  have hε_sq : ∀ p ∈ P_forb, bulkEps F p.1 p.2 ^ 2 = 1 := fun p hp => by
    rcases hε_pm p hp with h | h <;> simp [h]
  have hε_c : ContinuousOn (fun p : Par × ℝ => bulkEps F p.1 p.2) P_forb := by
    have hdiff_c : ContinuousOn (fun p : Par × ℝ => p.2 - F.B 0 p.1 0) P_forb := by
      have hB0 : ContinuousOn (fun p : Par × ℝ => F.B 0 p.1 0) P := by
        have h1 := (hreg.2.2 0 (Nat.zero_le 4)).comp
          ((continuous_fst.prodMk continuous_const).continuousOn (s := P))
          (fun p hp => ⟨hp.1, le_rfl, F.L_pos.le⟩)
        refine h1.congr fun p _ => ?_; simp [iteratedDerivWithin_zero]
      exact continuousOn_snd.sub (hB0.mono fun p hp => hp.1)
    intro p0 hp0
    have hum_pos : 0 < F.uMinus p0.1 p0.2 := by linarith [hp0.2]
    have hXne := (bulk_forb_sign hhyp hreg hband hgeom hoverlap hp0.1.1 hp0.1.2 hum_pos).1
    rcases lt_or_gt_of_ne hXne with hneg | hpos
    · have hev : ∀ᶠ p in 𝓝[P_forb] p0, p.2 - F.B 0 p.1 0 < 0 :=
        (hdiff_c p0 hp0).eventually (Iio_mem_nhds (sub_neg.mpr hneg))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with p hp
      unfold bulkEps; rw [sign_neg hp, sign_neg (sub_neg.mpr hneg)]
    · have hev : ∀ᶠ p in 𝓝[P_forb] p0, 0 < p.2 - F.B 0 p.1 0 :=
        (hdiff_c p0 hp0).eventually (Ioi_mem_nhds (sub_pos.mpr hpos))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with p hp
      unfold bulkEps; rw [sign_pos hp, sign_pos (sub_pos.mpr hpos)]
  -- Step 2: Regularity of `bulkForbQ` and choose `εL > 0`
  have ha_neg : a < 0 := by simp only [a]; linarith
  have ⟨_, _, hExt_c⟩ := bulkQExt_reg (Jlo := Jlo) (Jhi := Jhi) hhyp hreg hgeom
  let qEps : Par × ℝ → ℝ → ℝ := bulkForbQ F
  let ucut : Par × ℝ → ℝ := fun p => F.uMinus p.1 p.2 - x0 / 3
  have hucut_pos : ∀ p ∈ P_forb, x0 / 6 ≤ ucut p := fun p hp => by simp only [ucut]; linarith [hp.2]
  have hucut_le : ∀ p ∈ P_forb, ucut p ≤ c + σ := fun p hp => by
    have hup := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp.1.1 hp.1.2
    simp only [ucut]; linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hx0_pos]
  have hqEps_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => qEps q.1 q.2) (P_forb ×ˢ Icc a (c + σ)) := by
    have h0 : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkQExt F q.1.1 q.1.2 q.2) (P_forb ×ˢ Icc a (c + σ)) := by
      refine ((hExt_c 0 (Nat.zero_le 4)).mono (Set.prod_mono_left fun (p : Par × ℝ) (hp : p ∈ P_forb) => hp.1)).congr fun q _ => ?_
      simp [iteratedDerivWithin_zero]
    exact (hε_c.comp continuous_fst.continuousOn (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ P_forb ×ˢ Icc a (c + σ)) => hq.1)).mul h0
  have hqEps_pos_0 : ∀ p ∈ P_forb, ∀ u ∈ Icc 0 (ucut p), 0 < qEps p u ∧ 4 * u < qEps p u ^ 2 := by
    intro p hp u hu
    have hum_pos : 0 < F.uMinus p.1 p.2 := by linarith [hp.2]
    have hup := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp.1.1 hp.1.2
    have hu_lt : u < F.uMinus p.1 p.2 := by simp only [ucut] at hu; linarith [hu.2]
    have hu_L : u < F.L := lt_of_le_of_lt (hu.2.trans (hucut_le p hp)) hgeom.2.2.2
    have hnum := (bulk_forb_sign hhyp hreg hband hgeom hoverlap hp.1.1 hp.1.2 hum_pos).2.1 u ⟨hu.1, hu_lt.le⟩
    have ⟨g, hg⟩ := hhyp
    have hGpos : 0 < F.G 0 p.1 u := lt_of_lt_of_le (hg p.1 hp.1.1).gstar_pos ((hg p.1 hp.1.1).G0_lb u ⟨hu.1, hu_L.le⟩)
    have hLpos : 0 < F.L - u := by linarith
    have hext : bulkQExt F p.1 p.2 u = bulkQRaw F p.1 p.2 u := hestenes4_of_nonneg (bulkQRaw F p.1 p.2) hu.1
    have hq_pos : 0 < qEps p u := by
      simp only [qEps, bulkForbQ, hext]; unfold bulkQRaw
      rw [← mul_div_assoc]
      exact div_pos hnum (Real.sqrt_pos.mpr (mul_pos hLpos hGpos))
    refine ⟨hq_pos, ?_⟩
    rcases hu.1.eq_or_lt with rfl | hu_pos
    · nlinarith only [hq_pos]
    · have hT_neg := hup.2.2.2.1 u ⟨hu_pos.le, hu_lt⟩
      have hfac := four_mul_sub_bulkQRaw_sq (F := F) (μ := p.1) (X := p.2) (u := u) (mul_pos hLpos hGpos)
      have h4_neg : 4 * u - bulkQRaw F p.1 p.2 u ^ 2 < 0 := by
        rw [hfac]; exact div_neg_of_neg_of_pos hT_neg (mul_pos hLpos hGpos)
      have hsq : qEps p u ^ 2 = bulkQRaw F p.1 p.2 u ^ 2 := by
        simp only [qEps, bulkForbQ, hext, mul_pow, hε_sq p hp, one_mul]
      linarith
  let a0 : ℝ := -((c + σ) / 32)
  have ha0_gt : a < a0 := by simp only [a, a0]; linarith
  have hεL_ex : ∃ εL : ℝ, 0 < εL ∧ εL ≤ (c + σ) / 32 ∧
      ∀ p ∈ P_forb, ∀ u ∈ Icc (-εL) (ucut p), 0 < qEps p u ∧ 4 * u < qEps p u ^ 2 := by
    have hDom : IsCompact (P_forb ×ˢ Icc a0 0) := hPforb_comp.prod isCompact_Icc
    have : CompactSpace ↑(P_forb ×ˢ Icc a0 0) := isCompact_iff_compactSpace.mp hDom
    have hq_sub : ContinuousOn (fun q : (Par × ℝ) × ℝ => qEps q.1 q.2) (P_forb ×ˢ Icc a0 0) :=
      hqEps_c.mono (Set.prod_mono_right (Icc_subset_Icc ha0_gt.le hctop_pos.le))
    let Sbad : Set ↑(P_forb ×ˢ Icc a0 0) :=
      {q | qEps q.1.1 q.1.2 ≤ 0} ∪ {q | qEps q.1.1 q.1.2 ^ 2 ≤ 4 * q.1.2}
    have hSbad_cl : IsClosed Sbad :=
      (isClosed_le hq_sub.domRestrict continuous_const).union
        (isClosed_le (hq_sub.domRestrict.pow 2) (continuous_const.mul (continuous_snd.comp continuous_subtype_val)))
    let B : Set ℝ := (fun q : (Par × ℝ) × ℝ => q.2) '' (Subtype.val '' Sbad)
    have hB_cl : IsClosed B := ((hSbad_cl.isCompact.image continuous_subtype_val).image (by fun_prop)).isClosed
    have h0_not : (0 : ℝ) ∉ B := by
      rintro ⟨q, ⟨⟨q', hq'm⟩, hbad, rfl⟩, hq0⟩
      change q'.2 = 0 at hq0
      have hpos := hqEps_pos_0 q'.1 hq'm.1 0 ⟨le_rfl, (by linarith [hucut_pos q'.1 hq'm.1])⟩
      rcases hbad with h1 | h2
      · change qEps q'.1 q'.2 ≤ 0 at h1; rw [hq0] at h1; linarith [hpos.1]
      · change qEps q'.1 q'.2 ^ 2 ≤ 4 * q'.2 at h2; rw [hq0] at h2; linarith [hpos.2]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hB_cl.isOpen_compl 0 h0_not
    refine ⟨min ((c + σ) / 32) (δ / 2), lt_min (by positivity) (half_pos hδ_pos), min_le_left _ _, fun p hp u hu => ?_⟩
    rcases le_or_gt 0 u with hu0 | hu_neg
    · exact hqEps_pos_0 p hp u ⟨hu0, hu.2⟩
    · have hu_icc : u ∈ Icc a0 0 := ⟨by simp only [a0]; linarith [hu.1, min_le_left ((c + σ) / 32) (δ / 2)], hu_neg.le⟩
      have hu_ball : u ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hu_neg]
        have : -u ≤ δ / 2 := by linarith [hu.1, min_le_right ((c + σ) / 32) (δ / 2)]
        linarith
      have hnot : u ∉ B := fun hB => hball hu_ball hB
      constructor <;> by_contra hle <;> push Not at hle
      · exact hnot ⟨(p, u), ⟨⟨(p, u), ⟨hp, hu_icc⟩⟩, Or.inl hle, rfl⟩, rfl⟩
      · exact hnot ⟨(p, u), ⟨⟨(p, u), ⟨hp, hu_icc⟩⟩, Or.inr hle, rfl⟩, rfl⟩
  obtain ⟨εL, hεL_pos, hεL_le, hqEps_pos⟩ := hεL_ex
  let gForb : Par × ℝ → ℝ → ℝ := bulkForbG F
  let Atilde : Par × ℝ → ℝ → ℝ := bulkForbAtilde F x0
  -- Step 3: Joint continuity of `Atilde` on `S_fext`
  have hAcut_c : ContinuousOn (fun p : Par × ℝ =>
      Fmod (ucut p) (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p))) P_forb := by
    have huc_c : ContinuousOn ucut P_forb := (hum_c.mono fun (p : Par × ℝ) (hp : p ∈ P_forb) => hp.1).sub continuousOn_const
    have hYcut_c : ContinuousOn (fun p : Par × ℝ => bulkWeberY F p.1 p.2 (ucut p)) P_forb := by
      have hrew : ∀ p ∈ P_forb, bulkWeberY F p.1 p.2 (ucut p) =
          2 * bulkRho F p.1 p.2 + (-(x0 / 3)) * η p (-(x0 / 3)) := by
        intro p hp
        have huc_in : ucut p ∈ Icc 0 (c + σ) := ⟨by linarith [hucut_pos p hp], hucut_le p hp⟩
        have hdist : |ucut p - F.uMinus p.1 p.2| < x0 := by
          have : ucut p - F.uMinus p.1 p.2 = -(x0 / 3) := by simp only [ucut]; ring
          rw [this, abs_neg, abs_of_pos (by positivity)]; linarith
        have hg := hglue p.1 hp.1.1 p.2 hp.1.2 (ucut p) huc_in hdist
        have : ucut p - F.uMinus p.1 p.2 = -(x0 / 3) := by simp only [ucut]; ring
        rwa [this] at hg
      refine ContinuousOn.congr ?_ hrew
      have hrho_c := (bulk_rho_and_turn_slope hK hhyp hreg hband hgeom hoverlap).2.1
      have hη_slice : ContinuousOn (fun p : Par × ℝ => η p (-(x0 / 3))) P_forb :=
        hη_c.comp (continuousOn_id.prodMk continuousOn_const) fun p hp => ⟨hp.1, by linarith, by linarith⟩
      exact (continuousOn_const.mul (hrho_c.mono fun (p : Par × ℝ) (hp : p ∈ P_forb) => hp.1)).add (continuousOn_const.mul hη_slice)
    have hZcut_c : ContinuousOn (fun p : Par × ℝ => bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p)) P_forb :=
      hε_c.mul hYcut_c
    have hFt_c : ContinuousOn (fun p : Par × ℝ =>
        Ftilde (ucut p) (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p))) P_forb := by
      refine Ftilde_contDiffOn3.continuousOn.comp (huc_c.prodMk hZcut_c) ?_
      intro p hp
      have huc_pos : 0 < ucut p := by linarith [hucut_pos p hp]
      have huc_lt : ucut p < F.uMinus p.1 p.2 := by simp only [ucut]; linarith
      have hAF_pos := bulkAF_pos hhyp hreg hband hgeom hoverlap hp.1.1 hp.1.2 huc_pos.le huc_lt
      have hZgt : 2 * Real.sqrt (ucut p) < bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p) := by
        have hYeq : bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p) = (existsUnique_Fmod_eq huc_pos.le hAF_pos).choose := by
          unfold bulkWeberY
          simp only [huc_lt, huc_pos.le, hAF_pos, and_self, ↓reduceDIte]
          rw [← mul_assoc, ← sq, hε_sq p hp, one_mul]
        rw [hYeq]
        exact (existsUnique_Fmod_eq huc_pos.le hAF_pos).choose_spec.1.1
      have hsq : (2 * Real.sqrt (ucut p)) ^ 2 = 4 * ucut p := by rw [mul_pow, Real.sq_sqrt huc_pos.le]; ring
      exact ⟨lt_of_le_of_lt (by positivity) hZgt, by nlinarith only [hZgt, hsq, Real.sqrt_nonneg (ucut p)]⟩
    unfold Fmod
    exact hFt_c.add ((continuousOn_const.mul huc_c).mul (huc_c.log fun p hp => (by linarith [hucut_pos p hp] : 0 < ucut p).ne'))
  let S_fext : Set ((Par × ℝ) × ℝ) := {q | q ∈ P_forb ×ˢ Icc (-εL) (c + σ) ∧ q.2 ≤ ucut q.1}
  have hAtilde_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => Atilde q.1 q.2) S_fext := by
    have huc_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => ucut q.1) S_fext :=
      ((hum_c.mono fun (p : Par × ℝ) (hp : p ∈ P_forb) => hp.1).sub continuousOn_const).comp
        continuous_fst.continuousOn (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ S_fext) => hq.1.1)
    have h1 : ContinuousOn (fun q : (Par × ℝ) × ℝ =>
        Fmod (ucut q.1) (bulkEps F q.1.1 q.1.2 * bulkWeberY F q.1.1 q.1.2 (ucut q.1)) -
        (1 / 2) * (ucut q.1 * Real.log (ucut q.1)) + (1 / 2) * (ucut q.1 - q.2)) S_fext :=
      ((hAcut_c.comp continuous_fst.continuousOn (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ S_fext) => hq.1.1)).sub
        (continuousOn_const.mul (huc_c.mul (huc_c.log fun q hq => (by linarith [hucut_pos q.1 hq.1.1] : 0 < ucut q.1).ne')))).add
        (continuousOn_const.mul (huc_c.sub continuousOn_snd))
    have hint_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => ∫ s in q.2..(ucut q.1), gForb q.1 s) S_fext := by
      have hrew : ∀ q ∈ S_fext, (∫ s in q.2..(ucut q.1), gForb q.1 s) =
          (ucut q.1 - q.2) * ∫ t in (0 : ℝ)..1, gForb q.1 (q.2 + t * (ucut q.1 - q.2)) := by
        intro q hq
        rcases hq.2.eq_or_lt with heq | hlt
        · rw [heq]; simp
        · have hne : ucut q.1 - q.2 ≠ 0 := sub_ne_zero.mpr hlt.ne'
          have hsub := intervalIntegral.integral_comp_mul_add (f := gForb q.1) (a := (0 : ℝ)) (b := 1)
            (c := ucut q.1 - q.2) (d := q.2) hne
          have h1' : ∀ t : ℝ, (ucut q.1 - q.2) * t + q.2 = q.2 + t * (ucut q.1 - q.2) := fun t => by ring
          simp_rw [h1'] at hsub
          simp only [smul_eq_mul, zero_mul, one_mul, add_zero, add_sub_cancel] at hsub
          rw [hsub, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      refine ContinuousOn.congr ?_ hrew
      refine (huc_c.sub continuousOn_snd).mul (continuousOn_integral_Icc_of_continuousOn zero_le_one ?_)
      have harg : ContinuousOn (fun w : ((Par × ℝ) × ℝ) × ℝ => (w.1.1, w.1.2 + w.2 * (ucut w.1.1 - w.1.2)))
          (S_fext ×ˢ Icc (0 : ℝ) 1) := by
        have hw11 : ContinuousOn (fun w : ((Par × ℝ) × ℝ) × ℝ => w.1.1) (S_fext ×ˢ Icc (0 : ℝ) 1) :=
          (continuous_fst.comp continuous_fst).continuousOn
        have hw12 : ContinuousOn (fun w : ((Par × ℝ) × ℝ) × ℝ => w.1.2) (S_fext ×ˢ Icc (0 : ℝ) 1) :=
          (continuous_snd.comp continuous_fst).continuousOn
        have hwuc : ContinuousOn (fun w : ((Par × ℝ) × ℝ) × ℝ => ucut w.1.1) (S_fext ×ˢ Icc (0 : ℝ) 1) :=
          huc_c.comp continuous_fst.continuousOn (fun w hw => hw.1)
        exact hw11.prodMk (hw12.add (continuousOn_snd.mul (hwuc.sub hw12)))
      have hg_base : ContinuousOn (fun q : (Par × ℝ) × ℝ => gForb q.1 q.2) S_fext := by
        have hq_sub : ContinuousOn (fun q : (Par × ℝ) × ℝ => qEps q.1 q.2) S_fext :=
          hqEps_c.mono fun q hq => ⟨hq.1.1, by simp only [a]; linarith [hq.1.2.1, hεL_le], hq.1.2.2⟩
        refine log_add_sqrt_sub_four_contDiffOn3.continuousOn.comp (continuousOn_snd.prodMk hq_sub) ?_
        intro q hq; exact hqEps_pos q.1 hq.1.1 q.2 ⟨hq.1.2.1, hq.2⟩
      exact hg_base.comp harg fun ⟨⟨p, u⟩, t⟩ ⟨⟨⟨hp, hu1, hu2⟩, hle⟩, ht⟩ =>
        ⟨⟨hp, by nlinarith only [hu1, hle, ht.1, ht.2], by nlinarith only [hu2, hucut_le p hp, ht.1, ht.2]⟩,
          by nlinarith only [hle, ht.1, ht.2]⟩
    exact h1.add hint_c
  -- Step 4: Identity `Ftilde u (bulkEps * bulkWeberY u) = Atilde p u` on `Icc 0 (ucut p)`
  have hAtilde_eq : ∀ p ∈ P_forb, ∀ u ∈ Icc 0 (ucut p),
      Ftilde u (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) = Atilde p u := by
    intro p hp u hu
    have huc_pos : 0 < ucut p := by linarith [hucut_pos p hp]
    have huc_lt : ucut p < F.uMinus p.1 p.2 := by simp only [ucut]; linarith
    have hu_lt : u < F.uMinus p.1 p.2 := lt_of_le_of_lt hu.2 huc_lt
    have hAF_u_pos := bulkAF_pos hhyp hreg hband hgeom hoverlap hp.1.1 hp.1.2 hu.1 hu_lt
    have hAF_c_pos := bulkAF_pos hhyp hreg hband hgeom hoverlap hp.1.1 hp.1.2 huc_pos.le huc_lt
    have hFmod_u : Fmod u (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) = bulkAF F p.1 p.2 u := by
      have hYeq : bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u = (existsUnique_Fmod_eq hu.1 hAF_u_pos).choose := by
        unfold bulkWeberY
        simp only [hu_lt, hu.1, hAF_u_pos, and_self, ↓reduceDIte]
        rw [← mul_assoc, ← sq, hε_sq p hp, one_mul]
      rw [hYeq]; exact (existsUnique_Fmod_eq hu.1 hAF_u_pos).choose_spec.1.2
    have hFmod_c : Fmod (ucut p) (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p)) = bulkAF F p.1 p.2 (ucut p) := by
      have hYeq : bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p) = (existsUnique_Fmod_eq huc_pos.le hAF_c_pos).choose := by
        unfold bulkWeberY
        simp only [huc_lt, huc_pos.le, hAF_c_pos, and_self, ↓reduceDIte]
        rw [← mul_assoc, ← sq, hε_sq p hp, one_mul]
      rw [hYeq]; exact (existsUnique_Fmod_eq huc_pos.le hAF_c_pos).choose_spec.1.2
    have hFtilde_u : Ftilde u (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) =
        bulkAF F p.1 p.2 u - (1 / 2) * (u * Real.log u) := by
      rw [← hFmod_u]; unfold Fmod; ring
    rw [hFtilde_u]; simp only [Atilde, bulkForbAtilde]
    change _ = Fmod (ucut p) (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p)) -
      (1 / 2) * (ucut p * Real.log (ucut p)) + (1 / 2) * (ucut p - u) + ∫ s in u..(ucut p), gForb p s
    rw [hFmod_c]
    have hg_cont : ContinuousOn (gForb p) (Icc u (ucut p)) := by
      have hq_c1 : ContinuousOn (qEps p) (Icc u (ucut p)) :=
        hqEps_c.comp (continuousOn_const.prodMk continuousOn_id) fun s hs =>
          ⟨hp, by dsimp only [id]; simp only [a]; linarith [hu.1, hs.1, hctop_pos], hs.2.trans (hucut_le p hp)⟩
      refine log_add_sqrt_sub_four_contDiffOn3.continuousOn.comp (continuousOn_id.prodMk hq_c1) ?_
      intro s hs; exact hqEps_pos p hp s ⟨by linarith [hu.1, hs.1], hs.2⟩
    have hint_g : IntervalIntegrable (gForb p) volume u (ucut p) := hg_cont.intervalIntegrable_of_Icc hu.2
    have hint_log : IntervalIntegrable (fun s : ℝ => (1 / 2) * Real.log s) volume u (ucut p) :=
      (intervalIntegral.intervalIntegrable_log').const_mul (1 / 2)
    have hlog_eval : ∫ s in u..(ucut p), (1 / 2) * Real.log s =
        (1 / 2) * (ucut p * Real.log (ucut p) - u * Real.log u - (ucut p - u)) := by
      rw [intervalIntegral.integral_const_mul, integral_log]; ring
    have hae_eq : ∀ᵐ s ∂volume, s ∈ uIoc u (ucut p) →
        arccoshR (bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s))) =
          gForb p s - (1 / 2) * Real.log s := by
      have hnull : volume ({(0 : ℝ)} : Set ℝ) = 0 := measure_singleton 0
      filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs0 hs
      rw [uIoc_of_le hu.2] at hs
      have hs_pos : 0 < s := lt_of_le_of_ne (le_trans hu.1 hs.1.le) (Ne.symm (by simpa using hs0))
      have hs_c : s ≤ c + σ := hs.2.trans (hucut_le p hp)
      have ⟨g, hg⟩ := hhyp
      have hGpos : 0 < F.G 0 p.1 s := lt_of_lt_of_le (hg p.1 hp.1.1).gstar_pos
        ((hg p.1 hp.1.1).G0_lb s ⟨hs_pos.le, hs_c.trans hgeom.2.2.2.le⟩)
      have hLpos : 0 < F.L - s := by linarith [hs_c, hgeom.2.2.2]
      have hq_rew : bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s)) =
          qEps p s / (2 * Real.sqrt s) := by
        symm; simp only [qEps, bulkForbQ]; unfold bulkQExt
        rw [hestenes4_of_nonneg (bulkQRaw F p.1 p.2) hs_pos.le, mul_div_assoc,
          bulkQRaw_div_two_sqrt hs_pos (mul_pos hLpos hGpos), ← mul_div_assoc]
      rw [hq_rew]
      have hpos := hqEps_pos p hp s ⟨by linarith, hs.2⟩
      rw [arccoshR_div_two_sqrt hs_pos hpos.2.le hpos.1]
      rfl
    have hcongr : ∫ s in u..(ucut p),
        arccoshR (bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s))) =
        ∫ s in u..(ucut p), (gForb p s - (1 / 2) * Real.log s) :=
      intervalIntegral.integral_congr_ae hae_eq
    have hint_diff : IntervalIntegrable
        (fun s => arccoshR (bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s))))
        volume u (ucut p) := by
      refine (intervalIntegrable_congr_ae ?_).mp (hint_g.sub hint_log)
      show ∀ᵐ s ∂volume.restrict (uIoc u (ucut p)),
        gForb p s - (1 / 2) * Real.log s =
          arccoshR (bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s)))
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hae_eq] with s hs hmem
      exact (hs hmem).symm
    have hint_tail : IntervalIntegrable
        (fun s => arccoshR (bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s))))
        volume (ucut p) (F.uMinus p.1 p.2) := by
      have hcont_t : ContinuousOn
          (fun s => arccoshR (bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s))))
          (Icc (ucut p) (F.uMinus p.1 p.2)) := by
        have hup := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp.1.1 hp.1.2
        have hrat : ContinuousOn
            (fun s => bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s)))
            (Icc (ucut p) (F.uMinus p.1 p.2)) := by
          refine (continuousOn_const.mul (continuousOn_const.sub ((hreg.2.1 p.1 hp.1.1).continuousOn.mono
            (Icc_subset_Icc huc_pos.le (by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2]))))).div ?_ ?_
          · refine continuousOn_const.mul (ContinuousOn.sqrt ?_)
            have hE_c : ContinuousOn (E0 F.L (F.G 0 p.1)) (Icc 0 F.L) := by
              unfold E0; exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (hreg.1.1 p.1 hp.1.1).continuousOn
            exact hE_c.mono (Icc_subset_Icc huc_pos.le (by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2]))
          · intro s hs
            have ⟨g, hg⟩ := hhyp
            have hs_pos : 0 < s := lt_of_lt_of_le huc_pos hs.1
            have hs_lt : s < F.L := lt_of_le_of_lt hs.2 (by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2])
            have hGpos : 0 < F.G 0 p.1 s := lt_of_lt_of_le (hg p.1 hp.1.1).gstar_pos ((hg p.1 hp.1.1).G0_lb s ⟨hs_pos.le, hs_lt.le⟩)
            have hEpos : 0 < E0 F.L (F.G 0 p.1) s := by
              unfold E0
              have : 0 < F.L - s := by linarith
              positivity
            positivity
        unfold arccoshR
        refine (hrat.add ((hrat.pow 2).sub continuousOn_const).sqrt).log ?_
        intro s hs
        have hum_pos : 0 < F.uMinus p.1 p.2 := by linarith [hp.2]
        have hs_pos : 0 < s := lt_of_lt_of_le huc_pos hs.1
        have hs_lt : s < F.L := lt_of_le_of_lt hs.2 (by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2])
        have hpos_num := (bulk_forb_sign hhyp hreg hband hgeom hoverlap hp.1.1 hp.1.2 hum_pos).2.1 s ⟨hs_pos.le, hs.2⟩
        have ⟨g, hg⟩ := hhyp
        have hGpos : 0 < F.G 0 p.1 s := lt_of_lt_of_le (hg p.1 hp.1.1).gstar_pos ((hg p.1 hp.1.1).G0_lb s ⟨hs_pos.le, hs_lt.le⟩)
        have hEpos : 0 < E0 F.L (F.G 0 p.1) s := by
          unfold E0
          have : 0 < F.L - s := by linarith
          positivity
        have h1' : 0 < bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s)) := by positivity
        have h2' : 0 ≤ Real.sqrt ((bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s))) ^ 2 - 1) :=
          Real.sqrt_nonneg _
        exact ne_of_gt (by dsimp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; linarith only [h1', h2'])
      exact hcont_t.intervalIntegrable_of_Icc huc_lt.le
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint_diff hint_tail
    have hsub_int := intervalIntegral.integral_sub hint_g hint_log
    unfold bulkAF at *
    linarith only [hadj, hcongr, hsub_int, hlog_eval]
  exact ⟨εL, hεL_pos, hεL_le, hε_pm, hε_c, hqEps_c, hqEps_pos, hAtilde_c, hAtilde_eq⟩

omit [TopologicalSpace Par] in
private lemma bulkEps_mul_bulkWeberY_forb {F : SymbolFamily Par} {μ : Par} {X u : ℝ}
    (hε_sq : bulkEps F μ X ^ 2 = 1) (hu0 : 0 ≤ u) (hult : u < F.uMinus μ X)
    (hAF : 0 < bulkAF F μ X u) :
    2 * Real.sqrt u < bulkEps F μ X * bulkWeberY F μ X u ∧
      Fmod u (bulkEps F μ X * bulkWeberY F μ X u) = bulkAF F μ X u := by
  have hYeq : bulkEps F μ X * bulkWeberY F μ X u = (existsUnique_Fmod_eq hu0 hAF).choose := by
    unfold bulkWeberY
    simp only [hult, hu0, hAF, and_self, ↓reduceDIte]
    rw [← mul_assoc, ← sq, hε_sq, one_mul]
  rw [hYeq]
  exact (existsUnique_Fmod_eq hu0 hAF).choose_spec.1

set_option maxHeartbeats 400000 in
/-- Step 5 of the forbidden away-from-turn analysis: pointwise construction of `Z_fext` on
`S_fext' := { q ∈ P_forb ×ˢ Icc (-εL') (c + σ) | q.2 ≤ u_- - x0 / 3 }`. -/
private lemma bulk_forb_Zext_build {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ x0 εL : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hx0_pos : 0 < x0) (hεL_pos : 0 < εL)
    (hPf_ne : ({p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2}).Nonempty)
    (hε_pm : ∀ p ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2},
      bulkEps F p.1 p.2 = 1 ∨ bulkEps F p.1 p.2 = -1)
    (hAtilde_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkForbAtilde F x0 q.1 q.2)
      {q | q ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2} ×ˢ Icc (-εL) (c + σ) ∧
        q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3})
    (hAtilde_eq : ∀ p ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2},
      ∀ u ∈ Icc 0 (F.uMinus p.1 p.2 - x0 / 3),
        Ftilde u (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) = bulkForbAtilde F x0 p u) :
    let P_forb : Set (Par × ℝ) := {p | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2}
    ∃ (εL' c_A0 z_lo z_hi : ℝ) (Z_fext : Par × ℝ → ℝ → ℝ),
      0 < εL' ∧ εL' ≤ εL ∧ 0 < c_A0 ∧ 0 < z_lo ∧ z_lo < z_hi ∧
      (∀ p ∈ P_forb, c_A0 ≤ bulkForbAtilde F x0 p 0) ∧
      (∀ q ∈ {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3},
        0 < Z_fext q.1 q.2 ∧ 4 * q.2 < Z_fext q.1 q.2 ^ 2 ∧
        Z_fext q.1 q.2 ≤ z_hi ∧ Ftilde q.2 (Z_fext q.1 q.2) = bulkForbAtilde F x0 q.1 q.2) ∧
      (∀ p ∈ P_forb, ∀ u ∈ Icc 0 (F.uMinus p.1 p.2 - x0 / 3),
        Z_fext p u = bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) ∧
      (∀ q ∈ {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3},
        q.2 < 0 → Z_fext q.1 q.2 ∈ Ioo z_lo z_hi) := by
  intro P_forb
  let P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi
  have hP_comp : IsCompact P := hK.prod isCompact_Icc
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have hctop_pos : 0 < c + σ := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hum_c : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) P :=
    bulk_uMinus_continuousOn hhyp hreg2 hband hgeom hoverlap
  have hPforb_comp : IsCompact P_forb := by
    have : CompactSpace ↑P := isCompact_iff_compactSpace.mp hP_comp
    have hcl : IsClosed {p : ↑P | x0 / 2 ≤ F.uMinus p.1.1 p.1.2} :=
      isClosed_le continuous_const hum_c.domRestrict
    have heq : P_forb = Subtype.val '' {p : ↑P | x0 / 2 ≤ F.uMinus p.1.1 p.1.2} := by
      ext p; simp only [P_forb, P, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]; tauto
    rw [heq]; exact hcl.isCompact.image continuous_subtype_val
  let Atilde : Par × ℝ → ℝ → ℝ := bulkForbAtilde F x0
  let ucut : Par × ℝ → ℝ := fun p => F.uMinus p.1 p.2 - x0 / 3
  have hε_sq : ∀ p ∈ P_forb, bulkEps F p.1 p.2 ^ 2 = 1 := fun p hp => by
    rcases hε_pm p hp with h | h <;> simp [h]
  have hucut_pos : ∀ p ∈ P_forb, x0 / 6 ≤ ucut p := fun p hp => by simp only [ucut]; linarith [hp.2]
  obtain ⟨CY, hCY_pos, hCY_bd⟩ := bulkWeberY_bound hK hhyp hreg hband hgeom hoverlap
  have hCY_nn : 0 ≤ CY := hCY_pos.le
  have hAt0_c : ContinuousOn (fun p : Par × ℝ => Atilde p 0) P_forb := by
    change ContinuousOn ((fun q : (Par × ℝ) × ℝ => bulkForbAtilde F x0 q.1 q.2) ∘ fun p : Par × ℝ => (p, (0 : ℝ))) P_forb
    exact hAtilde_c.comp (continuousOn_id.prodMk continuousOn_const) fun p hp =>
      ⟨⟨hp, by linarith, hctop_pos.le⟩, by linarith [hp.2, hx0_pos]⟩
  obtain ⟨pA0, hpA0, hmin_A0⟩ := hPforb_comp.exists_isMinOn hPf_ne hAt0_c
  let c_A0 : ℝ := Atilde pA0 0
  have hcA0_pos : 0 < c_A0 := by
    have h1 := hAtilde_eq pA0 hpA0 0 ⟨le_rfl, by linarith [hpA0.2, hx0_pos]⟩
    have hAF0 := bulkAF_pos hhyp hreg hband hgeom hoverlap hpA0.1.1 hpA0.1.2 le_rfl (by linarith [hpA0.2])
    have ⟨_, hF0⟩ := bulkEps_mul_bulkWeberY_forb (hε_sq pA0 hpA0) le_rfl (by linarith [hpA0.2]) hAF0
    unfold Fmod at hF0; simp only [zero_mul, mul_zero, add_zero] at hF0
    simp only [c_A0]; linarith only [h1, hF0, hAF0]
  let z_lo : ℝ := Real.sqrt c_A0
  let z_hi : ℝ := CY + 2 * Real.sqrt (c + σ) + 1
  have hzlo_pos : 0 < z_lo := Real.sqrt_pos.mpr hcA0_pos
  have hzhi_gt : z_lo < z_hi := by
    have h1 : (bulkEps F pA0.1 pA0.2 * bulkWeberY F pA0.1 pA0.2 0) ^ 2 = 4 * c_A0 := by
      have heq := hAtilde_eq pA0 hpA0 0 ⟨le_rfl, by linarith [hpA0.2, hx0_pos]⟩
      have hAF0 := bulkAF_pos hhyp hreg hband hgeom hoverlap hpA0.1.1 hpA0.1.2 le_rfl (by linarith [hpA0.2])
      have hZpos : 0 < bulkEps F pA0.1 pA0.2 * bulkWeberY F pA0.1 pA0.2 0 := by
        simpa using (bulkEps_mul_bulkWeberY_forb (hε_sq pA0 hpA0) le_rfl (by linarith [hpA0.2]) hAF0).1
      unfold Ftilde at heq; simp only [mul_zero, sub_zero, zero_mul, Real.sqrt_sq hZpos.le] at heq
      simp only [c_A0]; linarith
    have habs : |bulkEps F pA0.1 pA0.2 * bulkWeberY F pA0.1 pA0.2 0| ≤ CY := by
      rw [abs_mul]; rcases hε_pm pA0 hpA0 with h | h <;>
        simp [h, hCY_bd pA0.1 hpA0.1.1 pA0.2 hpA0.1.2 0 ⟨le_rfl, hctop_pos.le⟩]
    have hsq : z_lo ^ 2 = c_A0 := Real.sq_sqrt hcA0_pos.le
    have hle : 2 * z_lo ≤ CY := by
      nlinarith only [h1, habs, hsq, sq_abs (bulkEps F pA0.1 pA0.2 * bulkWeberY F pA0.1 pA0.2 0),
        abs_nonneg (bulkEps F pA0.1 pA0.2 * bulkWeberY F pA0.1 pA0.2 0), hzlo_pos, hCY_nn]
    simp only [z_hi]; linarith [Real.sqrt_nonneg (c + σ)]
  have hεL'_ex : ∃ εL' : ℝ, 0 < εL' ∧ εL' ≤ εL ∧
      ∀ p ∈ P_forb, ∀ u ∈ Icc (-εL') 0, Ftilde u z_lo < Atilde p u ∧ Atilde p u < Ftilde u z_hi := by
    have hDom : IsCompact (P_forb ×ˢ Icc (-εL) 0) := hPforb_comp.prod isCompact_Icc
    have : CompactSpace ↑(P_forb ×ˢ Icc (-εL) 0) := isCompact_iff_compactSpace.mp hDom
    have hA_sub : ContinuousOn (fun q : (Par × ℝ) × ℝ => Atilde q.1 q.2) (P_forb ×ˢ Icc (-εL) 0) :=
      hAtilde_c.mono fun q hq => ⟨⟨hq.1, hq.2.1, hq.2.2.trans hctop_pos.le⟩, hq.2.2.trans (by linarith [hq.1.2, hx0_pos])⟩
    have hFlo_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => Ftilde q.2 z_lo) (P_forb ×ˢ Icc (-εL) 0) :=
      Ftilde_contDiffOn3.continuousOn.comp (continuousOn_snd.prodMk continuousOn_const)
        fun q hq => ⟨hzlo_pos, by nlinarith only [hq.2.2, hzlo_pos]⟩
    have hFhi_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => Ftilde q.2 z_hi) (P_forb ×ˢ Icc (-εL) 0) :=
      Ftilde_contDiffOn3.continuousOn.comp (continuousOn_snd.prodMk continuousOn_const)
        fun q hq => ⟨by linarith, by nlinarith only [hq.2.2, hzlo_pos, hzhi_gt]⟩
    let Sbad : Set ↑(P_forb ×ˢ Icc (-εL) 0) :=
      {q | Atilde q.1.1 q.1.2 ≤ Ftilde q.1.2 z_lo} ∪ {q | Ftilde q.1.2 z_hi ≤ Atilde q.1.1 q.1.2}
    have hSbad_cl : IsClosed Sbad :=
      (isClosed_le hA_sub.domRestrict hFlo_c.domRestrict).union (isClosed_le hFhi_c.domRestrict hA_sub.domRestrict)
    let B : Set ℝ := (fun q : (Par × ℝ) × ℝ => q.2) '' (Subtype.val '' Sbad)
    have hB_cl : IsClosed B := ((hSbad_cl.isCompact.image continuous_subtype_val).image (by fun_prop)).isClosed
    have h0_not : (0 : ℝ) ∉ B := by
      rintro ⟨q, ⟨⟨q', hq'm⟩, hbad, rfl⟩, hq0⟩
      change q'.2 = 0 at hq0
      have hge : c_A0 ≤ Atilde q'.1 0 := isMinOn_iff.mp hmin_A0 q'.1 hq'm.1
      have hFlo0 : Ftilde 0 z_lo = (1 / 4) * c_A0 := by
        unfold Ftilde; simp only [mul_zero, sub_zero, zero_mul, add_zero, Real.sqrt_sq hzlo_pos.le]
        rw [div_mul_eq_mul_div, ← sq, Real.sq_sqrt hcA0_pos.le]; ring
      have hFhi0 : Ftilde 0 z_hi = (1 / 4) * z_hi ^ 2 := by
        unfold Ftilde; simp only [mul_zero, sub_zero, zero_mul, add_zero, Real.sqrt_sq (by linarith : 0 ≤ z_hi)]; ring
      have hAt0_le : Atilde q'.1 0 ≤ (1 / 4) * CY ^ 2 := by
        have heq := hAtilde_eq q'.1 hq'm.1 0 ⟨le_rfl, by linarith [hq'm.1.2, hx0_pos]⟩
        have hAF0 := bulkAF_pos hhyp hreg hband hgeom hoverlap hq'm.1.1.1 hq'm.1.1.2 le_rfl (by linarith [hq'm.1.2])
        have hZpos : 0 < bulkEps F q'.1.1 q'.1.2 * bulkWeberY F q'.1.1 q'.1.2 0 := by
          simpa using (bulkEps_mul_bulkWeberY_forb (hε_sq q'.1 hq'm.1) le_rfl (by linarith [hq'm.1.2]) hAF0).1
        have habs : |bulkEps F q'.1.1 q'.1.2 * bulkWeberY F q'.1.1 q'.1.2 0| ≤ CY := by
          rw [abs_mul]; rcases hε_pm q'.1 hq'm.1 with h | h <;>
            simp [h, hCY_bd q'.1.1 hq'm.1.1.1 q'.1.2 hq'm.1.1.2 0 ⟨le_rfl, hctop_pos.le⟩]
        unfold Ftilde at heq; simp only [mul_zero, sub_zero, zero_mul, add_zero, Real.sqrt_sq hZpos.le] at heq
        simp only [Atilde]
        nlinarith only [heq, habs, sq_abs (bulkEps F q'.1.1 q'.1.2 * bulkWeberY F q'.1.1 q'.1.2 0),
          abs_nonneg (bulkEps F q'.1.1 q'.1.2 * bulkWeberY F q'.1.1 q'.1.2 0), hCY_nn]
      rcases hbad with h1 | h2
      · change Atilde q'.1 q'.2 ≤ Ftilde q'.2 z_lo at h1; rw [hq0, hFlo0] at h1; linarith only [h1, hge, hcA0_pos]
      · change Ftilde q'.2 z_hi ≤ Atilde q'.1 q'.2 at h2; rw [hq0, hFhi0] at h2
        have : CY < z_hi := by simp only [z_hi]; linarith [Real.sqrt_nonneg (c + σ)]
        nlinarith only [h2, hAt0_le, this, hCY_nn]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hB_cl.isOpen_compl 0 h0_not
    use min εL (δ / 2)
    refine ⟨lt_min hεL_pos (half_pos hδ_pos), min_le_left _ _, fun p hp u hu => ?_⟩
    have hu_icc : u ∈ Icc (-εL) 0 := ⟨by linarith [hu.1, min_le_left εL (δ / 2)], hu.2⟩
    have hu_ball : u ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hu.2]
      have : -u ≤ δ / 2 := by linarith [hu.1, min_le_right εL (δ / 2)]
      linarith
    have hnot : u ∉ B := fun hB => hball hu_ball hB
    constructor <;> by_contra hle <;> push Not at hle
    · exact hnot ⟨(p, u), ⟨⟨(p, u), ⟨hp, hu_icc⟩⟩, Or.inl hle, rfl⟩, rfl⟩
    · exact hnot ⟨(p, u), ⟨⟨(p, u), ⟨hp, hu_icc⟩⟩, Or.inr hle, rfl⟩, rfl⟩
  obtain ⟨εL', hεL'_pos, hεL'_le, hF_bracket⟩ := hεL'_ex
  have hzneg_ex : ∀ p ∈ P_forb, ∀ u ∈ Icc (-εL') 0,
      ∃! z, z ∈ Ioo z_lo z_hi ∧ Ftilde u z = Atilde p u := by
    intro p hp u hu
    have hcont : ContinuousOn (Ftilde u) (Icc z_lo z_hi) :=
      Ftilde_contDiffOn3.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun z hz => ⟨lt_of_lt_of_le hzlo_pos hz.1, by simp only [id_eq]; nlinarith only [hu.2, hz.1, hzlo_pos]⟩
    have ⟨hlo, hhi⟩ := hF_bracket p hp u hu
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hzhi_gt.le hcont ⟨hlo.le, hhi.le⟩
    have hz_ioo : z ∈ Ioo z_lo z_hi := ⟨lt_of_le_of_ne hz_mem.1 (fun h => by rw [← h] at hz_eq; linarith),
      lt_of_le_of_ne hz_mem.2 (fun h => by rw [h] at hz_eq; linarith)⟩
    refine ⟨z, ⟨hz_ioo, hz_eq⟩, fun z' ⟨hz'ioo, hz'eq⟩ => ?_⟩
    exact (Ftilde_strictMonoOn hzlo_pos (by nlinarith only [hu.2, hzlo_pos]) hzhi_gt.le).injOn
      (Ioo_subset_Icc_self hz'ioo) (Ioo_subset_Icc_self hz_ioo) (hz'eq.trans hz_eq.symm)
  classical
  let S_fext' : Set ((Par × ℝ) × ℝ) := {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ ucut q.1}
  let Z_fext : Par × ℝ → ℝ → ℝ := fun p u =>
    if 0 ≤ u then bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u
    else if h : p ∈ P_forb ∧ u ∈ Icc (-εL') 0 then (hzneg_ex p h.1 u h.2).choose else 0
  have hZ_spec_goal : ∀ q ∈ S_fext',
      0 < Z_fext q.1 q.2 ∧ 4 * q.2 < Z_fext q.1 q.2 ^ 2 ∧
      Z_fext q.1 q.2 ≤ z_hi ∧ Ftilde q.2 (Z_fext q.1 q.2) = bulkForbAtilde F x0 q.1 q.2 := by
    intro q hq
    by_cases hu0 : 0 ≤ q.2
    · have hZeq : Z_fext q.1 q.2 = bulkEps F q.1.1 q.1.2 * bulkWeberY F q.1.1 q.1.2 q.2 := by
        simp only [Z_fext, hu0, ↓reduceIte]
      rw [hZeq]
      have hult : q.2 < F.uMinus q.1.1 q.1.2 := by linarith [hq.2, show ucut q.1 = F.uMinus q.1.1 q.1.2 - x0 / 3 from rfl]
      have hAF := bulkAF_pos hhyp hreg hband hgeom hoverlap hq.1.1.1.1 hq.1.1.1.2 hu0 hult
      have hZgt := (bulkEps_mul_bulkWeberY_forb (hε_sq q.1 hq.1.1) hu0 hult hAF).1
      have hsq : (2 * Real.sqrt q.2) ^ 2 = 4 * q.2 := by rw [mul_pow, Real.sq_sqrt hu0]; ring
      have habs : |bulkEps F q.1.1 q.1.2 * bulkWeberY F q.1.1 q.1.2 q.2| ≤ CY := by
        rw [abs_mul]; rcases hε_pm q.1 hq.1.1 with h | h <;>
          simp [h, hCY_bd q.1.1 hq.1.1.1.1 q.1.2 hq.1.1.1.2 q.2 ⟨hu0, hq.1.2.2⟩]
      refine ⟨lt_of_le_of_lt (by positivity) hZgt, by nlinarith only [hZgt, hsq, Real.sqrt_nonneg q.2],
        (le_abs_self _).trans (habs.trans (by simp only [z_hi]; linarith [Real.sqrt_nonneg (c + σ)])),
        hAtilde_eq q.1 hq.1.1 q.2 ⟨hu0, hq.2⟩⟩
    · have hu_neg : q.2 < 0 := not_le.mp hu0
      have hmem : q.1 ∈ P_forb ∧ q.2 ∈ Icc (-εL') 0 := ⟨hq.1.1, hq.1.2.1, hu_neg.le⟩
      have hZeq : Z_fext q.1 q.2 = (hzneg_ex q.1 hmem.1 q.2 hmem.2).choose := by
        simp only [Z_fext, hu0, ↓reduceIte, hmem.1, hmem.2, and_self, ↓reduceDIte]
      rw [hZeq]
      have hsp := (hzneg_ex q.1 hmem.1 q.2 hmem.2).choose_spec.1
      exact ⟨lt_trans hzlo_pos hsp.1.1, by nlinarith only [hu_neg, hzlo_pos, hsp.1.1], hsp.1.2.le, hsp.2⟩
  have hZ_neg_goal : ∀ q ∈ S_fext', q.2 < 0 → Z_fext q.1 q.2 ∈ Ioo z_lo z_hi := by
    intro q hq hu_neg
    have hmem : q.1 ∈ P_forb ∧ q.2 ∈ Icc (-εL') 0 := ⟨hq.1.1, hq.1.2.1, hu_neg.le⟩
    have hZeq : Z_fext q.1 q.2 = (hzneg_ex q.1 hmem.1 q.2 hmem.2).choose := by
      simp only [Z_fext, not_le.mpr hu_neg, ↓reduceIte, hmem.1, hmem.2, and_self, ↓reduceDIte]
    rw [hZeq]; exact (hzneg_ex q.1 hmem.1 q.2 hmem.2).choose_spec.1.1
  have hA0_lb_goal : ∀ p ∈ P_forb, c_A0 ≤ bulkForbAtilde F x0 p 0 := fun p hp => isMinOn_iff.mp hmin_A0 p hp
  have hZ_pos_goal : ∀ p ∈ P_forb, ∀ u ∈ Icc 0 (F.uMinus p.1 p.2 - x0 / 3),
      Z_fext p u = bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u :=
    fun p _ u hu => by simp only [Z_fext, hu.1, ↓reduceIte]
  exact ⟨εL', c_A0, z_lo, z_hi, Z_fext, hεL'_pos, hεL'_le, hcA0_pos, hzlo_pos, hzhi_gt,
    hA0_lb_goal, hZ_spec_goal, hZ_pos_goal, hZ_neg_goal⟩

set_option maxHeartbeats 400000 in
/-- Step 6 of the forbidden away-from-turn analysis: joint continuity of `Z_fext` on `S_fext'`
via compact cluster-point uniqueness. -/
private lemma bulk_forb_Zext_cont {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ x0 εL εL' c_A0 z_lo z_hi : ℝ}
    {Z_fext : Par × ℝ → ℝ → ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hx0_pos : 0 < x0) (hεL'_le : εL' ≤ εL) (hcA0_pos : 0 < c_A0) (hzlo_pos : 0 < z_lo) (hzhi_gt : z_lo < z_hi)
    (hε_pm : ∀ p ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2},
      bulkEps F p.1 p.2 = 1 ∨ bulkEps F p.1 p.2 = -1)
    (hAtilde_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkForbAtilde F x0 q.1 q.2)
      {q | q ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2} ×ˢ Icc (-εL) (c + σ) ∧
        q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3})
    (hA0_lb : ∀ p ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2},
      c_A0 ≤ bulkForbAtilde F x0 p 0)
    (hZfext_spec : ∀ q ∈ {q | q ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2} ×ˢ Icc (-εL') (c + σ) ∧
        q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3},
      0 < Z_fext q.1 q.2 ∧ 4 * q.2 < Z_fext q.1 q.2 ^ 2 ∧
      Z_fext q.1 q.2 ≤ z_hi ∧ Ftilde q.2 (Z_fext q.1 q.2) = bulkForbAtilde F x0 q.1 q.2)
    (hZfext_pos : ∀ p ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2},
      ∀ u ∈ Icc 0 (F.uMinus p.1 p.2 - x0 / 3),
        Z_fext p u = bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u)
    (hZfext_neg_mem : ∀ q ∈ {q | q ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2} ×ˢ Icc (-εL') (c + σ) ∧
        q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3},
      q.2 < 0 → Z_fext q.1 q.2 ∈ Ioo z_lo z_hi) :
    let P_forb : Set (Par × ℝ) := {p | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2}
    ContinuousOn (fun q : (Par × ℝ) × ℝ => Z_fext q.1 q.2)
      {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3} := by
  intro P_forb
  let Atilde : Par × ℝ → ℝ → ℝ := bulkForbAtilde F x0
  let ucut : Par × ℝ → ℝ := fun p => F.uMinus p.1 p.2 - x0 / 3
  let S_fext' : Set ((Par × ℝ) × ℝ) := {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ ucut q.1}
  have hε_sq : ∀ p ∈ P_forb, bulkEps F p.1 p.2 ^ 2 = 1 := fun p hp => by
    rcases hε_pm p hp with h | h <;> simp [h]
  intro q0 hq0
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
    (eventually_nhdsWithin_of_forall fun q hq => ⟨(hZfext_spec q hq).1.le, (hZfext_spec q hq).2.2.1⟩)
    fun z _ hz => ?_
  let l : Filter ((Par × ℝ) × ℝ) := 𝓝[S_fext'] q0 ⊓ Filter.comap (fun q => Z_fext q.1 q.2) (𝓝 z)
  have hl_ne : l.NeBot := by
    have hmap : (Filter.map (fun q : (Par × ℝ) × ℝ => Z_fext q.1 q.2) l).NeBot := by
      dsimp only [l]; rw [inf_comm, Filter.push_pull']; exact hz
    exact hmap.of_map
  have hl_q : Tendsto id l (𝓝[S_fext'] q0) := tendsto_id.mono_left inf_le_left
  have hl_z : Tendsto (fun q => Z_fext q.1 q.2) l (𝓝 z) := tendsto_comap.mono_left inf_le_right
  have hl_S : ∀ᶠ q in l, q ∈ S_fext' := Filter.mem_inf_of_left self_mem_nhdsWithin
  have hu_lim : Tendsto (fun q : (Par × ℝ) × ℝ => q.2) l (𝓝 q0.2) :=
    continuous_snd.continuousAt.tendsto.comp (hl_q.mono_right nhdsWithin_le_nhds)
  have hS_sub_L : S_fext' ⊆ {q | q ∈ P_forb ×ˢ Icc (-εL) (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3} :=
    fun q hq => ⟨⟨hq.1.1, by linarith [hq.1.2.1, hεL'_le], hq.1.2.2⟩, hq.2⟩
  have hA_lim : Tendsto (fun q : (Par × ℝ) × ℝ => Atilde q.1 q.2) l (𝓝 (Atilde q0.1 q0.2)) :=
    ((hAtilde_c.mono hS_sub_L) q0 hq0).tendsto.comp hl_q
  have hz_nn : 0 ≤ z := ge_of_tendsto hl_z (by filter_upwards [hl_S] with q hq; exact (hZfext_spec q hq).1.le)
  have hz_sq_ge : 4 * q0.2 ≤ z ^ 2 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hu_lim) (hl_z.pow 2)
      (by filter_upwards [hl_S] with q hq; exact (hZfext_spec q hq).2.1.le)
  rcases lt_or_ge q0.2 0 with hq0_neg | hq0_nn
  · have hev_neg : ∀ᶠ q in l, q.2 < 0 := hu_lim.eventually (Iio_mem_nhds hq0_neg)
    have hz_mem : z ∈ Icc z_lo z_hi := by
      refine ⟨ge_of_tendsto hl_z ?_, le_of_tendsto hl_z ?_⟩
      · filter_upwards [hl_S, hev_neg] with q hq hqn
        exact (hZfext_neg_mem q hq hqn).1.le
      · filter_upwards [hl_S] with q hq; exact (hZfext_spec q hq).2.2.1
    have hopen : IsOpen {r : ℝ × ℝ | 0 < r.2 ∧ 4 * r.1 < r.2 ^ 2} :=
      (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (by fun_prop : Continuous fun r : ℝ × ℝ => 4 * r.1)
          (by fun_prop : Continuous fun r : ℝ × ℝ => r.2 ^ 2))
    have hmem0 : (q0.2, z) ∈ {r : ℝ × ℝ | 0 < r.2 ∧ 4 * r.1 < r.2 ^ 2} :=
      ⟨lt_of_lt_of_le hzlo_pos hz_mem.1, by nlinarith only [hq0_neg, hzlo_pos, hz_mem.1]⟩
    have hFt_lim : Tendsto (fun q : (Par × ℝ) × ℝ => Ftilde q.2 (Z_fext q.1 q.2)) l (𝓝 (Ftilde q0.2 z)) :=
      (Ftilde_contDiffOn3.continuousOn.continuousAt (hopen.mem_nhds hmem0)).tendsto.comp (hu_lim.prodMk_nhds hl_z)
    have hFeq : Ftilde q0.2 z = Atilde q0.1 q0.2 :=
      tendsto_nhds_unique hFt_lim (hA_lim.congr' (by filter_upwards [hl_S] with q hq; exact (hZfext_spec q hq).2.2.2.symm))
    have h0sp := hZfext_spec q0 hq0
    have hZ0_mem := hZfext_neg_mem q0 hq0 hq0_neg
    exact (Ftilde_strictMonoOn hzlo_pos (by nlinarith only [hq0_neg, hzlo_pos]) hzhi_gt.le).injOn
      hz_mem (Ioo_subset_Icc_self hZ0_mem) (hFeq.trans h0sp.2.2.2.symm)
  · have hz_pos : 0 < z := by
      rcases hq0_nn.eq_or_lt with h0 | hpos
      · by_contra hnot
        have hz0 : z = 0 := le_antisymm (not_lt.mp hnot) hz_nn
        have hev_small : ∀ᶠ q in l, Z_fext q.1 q.2 < z_lo :=
          hl_z.eventually (Iio_mem_nhds (by rw [hz0]; exact hzlo_pos))
        have hle_ev : ∀ᶠ q in l, Atilde q.1 q.2 ≤ (1 / 4) * Z_fext q.1 q.2 ^ 2 - (1 / 2) * (q.2 * Real.log q.2) := by
          filter_upwards [hl_S, hev_small] with q hq hZ_lt
          have hq2_nn : 0 ≤ q.2 := by
            by_contra hneg; push Not at hneg
            linarith [(hZfext_neg_mem q hq hneg).1, hZ_lt]
          have hsp := hZfext_spec q hq
          have hge2 : 2 * Real.sqrt q.2 ≤ Z_fext q.1 q.2 := by
            have hsq : (2 * Real.sqrt q.2) ^ 2 = 4 * q.2 := by rw [mul_pow, Real.sq_sqrt hq2_nn]; ring
            nlinarith only [hsp.1, hsp.2.1, hsq, Real.sqrt_nonneg q.2]
          have hFmod_le : Fmod q.2 (Z_fext q.1 q.2) ≤ (1 / 4) * Z_fext q.1 q.2 ^ 2 := by
            rw [Fmod_eq_integral hq2_nn hge2]
            have hmono : (∫ t in (2 * Real.sqrt q.2)..(Z_fext q.1 q.2), (1 / 2) * Real.sqrt (t ^ 2 - 4 * q.2)) ≤
                ∫ t in (2 * Real.sqrt q.2)..(Z_fext q.1 q.2), (1 / 2) * t := by
              refine intervalIntegral.integral_mono_on hge2
                (Continuous.intervalIntegrable (by fun_prop) _ _)
                (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
              have hsq_le : Real.sqrt (t ^ 2 - 4 * q.2) ≤ t := by
                rw [Real.sqrt_le_iff]; exact ⟨by linarith [ht.1, Real.sqrt_nonneg q.2], by linarith⟩
              linarith
            have heval : ∫ t in (2 * Real.sqrt q.2)..(Z_fext q.1 q.2), (1 / 2) * t =
                (1 / 4) * (Z_fext q.1 q.2 ^ 2 - (2 * Real.sqrt q.2) ^ 2) := by
              rw [intervalIntegral.integral_const_mul, integral_id]; ring
            have hsq4 : (2 * Real.sqrt q.2) ^ 2 = 4 * q.2 := by rw [mul_pow, Real.sq_sqrt hq2_nn]; ring
            linarith only [hmono, heval, hsq4, hq2_nn]
          change bulkForbAtilde F x0 q.1 q.2 ≤ _
          rw [← hsp.2.2.2]; unfold Fmod at hFmod_le; linarith only [hFmod_le]
        have hrhs_lim : Tendsto (fun q : (Par × ℝ) × ℝ => (1 / 4) * Z_fext q.1 q.2 ^ 2 - (1 / 2) * (q.2 * Real.log q.2)) l (𝓝 0) := by
          have h1 : Tendsto (fun q : (Par × ℝ) × ℝ => (1 / 4) * Z_fext q.1 q.2 ^ 2) l (𝓝 ((1 / 4) * z ^ 2)) :=
            tendsto_const_nhds.mul (hl_z.pow 2)
          have h2 : Tendsto (fun q : (Par × ℝ) × ℝ => (1 / 2) * (q.2 * Real.log q.2)) l (𝓝 ((1 / 2) * (q0.2 * Real.log q0.2))) :=
            tendsto_const_nhds.mul (Real.continuous_mul_log.continuousAt.tendsto.comp hu_lim)
          simpa only [hz0, ← h0, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero] using h1.sub h2
        have hle0 : Atilde q0.1 q0.2 ≤ 0 := le_of_tendsto_of_tendsto hA_lim hrhs_lim hle_ev
        have hge : c_A0 ≤ Atilde q0.1 0 := hA0_lb q0.1 hq0.1.1
        rw [← h0] at hle0; linarith only [hle0, hge, hcA0_pos]
      · have h1 : 2 * Real.sqrt q0.2 ≤ z := by
          have hsq : (2 * Real.sqrt q0.2) ^ 2 = 4 * q0.2 := by rw [mul_pow, Real.sq_sqrt hpos.le]; ring
          nlinarith only [hz_sq_ge, hsq, hz_nn, Real.sqrt_nonneg q0.2]
        exact lt_of_lt_of_le (by positivity) h1
    have hFt_lim : Tendsto (fun q : (Par × ℝ) × ℝ => Ftilde q.2 (Z_fext q.1 q.2)) l (𝓝 (Ftilde q0.2 z)) := by
      unfold Ftilde
      have hrad_lim : Tendsto (fun q : (Par × ℝ) × ℝ => Real.sqrt (Z_fext q.1 q.2 ^ 2 - 4 * q.2)) l
          (𝓝 (Real.sqrt (z ^ 2 - 4 * q0.2))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp ((hl_z.pow 2).sub (tendsto_const_nhds.mul hu_lim))
      have hlog_lim : Tendsto (fun q : (Par × ℝ) × ℝ =>
          Real.log (Z_fext q.1 q.2 + Real.sqrt (Z_fext q.1 q.2 ^ 2 - 4 * q.2))) l
          (𝓝 (Real.log (z + Real.sqrt (z ^ 2 - 4 * q0.2)))) :=
        (Real.continuousAt_log (by
          have : 0 ≤ Real.sqrt (z ^ 2 - 4 * q0.2) := Real.sqrt_nonneg _
          positivity)).tendsto.comp (hl_z.add hrad_lim)
      exact (((hl_z.div_const 4).mul hrad_lim).sub (hu_lim.mul hlog_lim)).add (hu_lim.mul tendsto_const_nhds)
    have hFeq : Ftilde q0.2 z = Atilde q0.1 q0.2 :=
      tendsto_nhds_unique hFt_lim (hA_lim.congr' (by filter_upwards [hl_S] with q hq; exact (hZfext_spec q hq).2.2.2.symm))
    have hFmod_eq : Fmod q0.2 z = Fmod q0.2 (Z_fext q0.1 q0.2) := by
      unfold Fmod; rw [hFeq, (hZfext_spec q0 hq0).2.2.2]
    have hult : q0.2 < F.uMinus q0.1.1 q0.1.2 := by linarith [hq0.2, show ucut q0.1 = F.uMinus q0.1.1 q0.1.2 - x0 / 3 from rfl]
    have hAF := bulkAF_pos hhyp hreg hband hgeom hoverlap hq0.1.1.1.1 hq0.1.1.1.2 hq0_nn hult
    have ⟨hZ0_gt, hFmod_Z0⟩ := bulkEps_mul_bulkWeberY_forb (hε_sq q0.1 hq0.1.1) hq0_nn hult hAF
    rw [← hZfext_pos q0.1 hq0.1.1 q0.2 ⟨hq0_nn, hq0.2⟩] at hZ0_gt hFmod_Z0
    have hFmod_pos : 0 < Fmod q0.2 z := by rw [hFmod_eq, hFmod_Z0]; exact hAF
    have hz_ge : 2 * Real.sqrt q0.2 ≤ z := by
      have hsq : (2 * Real.sqrt q0.2) ^ 2 = 4 * q0.2 := by rw [mul_pow, Real.sq_sqrt hq0_nn]; ring
      nlinarith only [hz_sq_ge, hsq, hz_nn, Real.sqrt_nonneg q0.2]
    have hz_gt : 2 * Real.sqrt q0.2 < z := by
      rcases hz_ge.eq_or_lt with heq | hgt
      · rw [← heq, Fmod_diag hq0_nn] at hFmod_pos; linarith
      · exact hgt
    exact (existsUnique_Fmod_eq hq0_nn hAF).unique ⟨hz_gt, hFmod_eq.trans hFmod_Z0⟩ ⟨hZ0_gt, hFmod_Z0⟩

/-- Steps 5–6 of the forbidden away-from-turn analysis: extend `bulkEps * bulkWeberY` past `u = 0`
to a jointly continuous solution `Z_fext` of `Ftilde u (Z_fext p u) = bulkForbAtilde F x0 p u` on
`S_fext' := { q ∈ P_forb ×ˢ Icc (-εL') (c + σ) | q.2 ≤ u_- - x0 / 3 }`. -/
private lemma bulk_forb_Zext_exists {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ x0 εL : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hx0_pos : 0 < x0) (hεL_pos : 0 < εL)
    (hPf_ne : ({p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2}).Nonempty)
    (hε_pm : ∀ p ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2},
      bulkEps F p.1 p.2 = 1 ∨ bulkEps F p.1 p.2 = -1)
    (hAtilde_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkForbAtilde F x0 q.1 q.2)
      {q | q ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2} ×ˢ Icc (-εL) (c + σ) ∧
        q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3})
    (hAtilde_eq : ∀ p ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2},
      ∀ u ∈ Icc 0 (F.uMinus p.1 p.2 - x0 / 3),
        Ftilde u (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) = bulkForbAtilde F x0 p u) :
    let P_forb : Set (Par × ℝ) := {p | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2}
    ∃ (εL' z_hi : ℝ) (Z_fext : Par × ℝ → ℝ → ℝ),
      0 < εL' ∧ εL' ≤ εL ∧ 0 < z_hi ∧
      (∀ q ∈ {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3},
        0 < Z_fext q.1 q.2 ∧ 4 * q.2 < Z_fext q.1 q.2 ^ 2 ∧
        Z_fext q.1 q.2 ≤ z_hi ∧ Ftilde q.2 (Z_fext q.1 q.2) = bulkForbAtilde F x0 q.1 q.2) ∧
      (∀ p ∈ P_forb, ∀ u ∈ Icc 0 (F.uMinus p.1 p.2 - x0 / 3),
        Z_fext p u = bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) ∧
      ContinuousOn (fun q : (Par × ℝ) × ℝ => Z_fext q.1 q.2)
        {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3} := by
  obtain ⟨εL', c_A0, z_lo, z_hi, Z_fext, hεL'_pos, hεL'_le, hcA0_pos, hzlo_pos, hzhi_gt,
      hA0_lb, hZfext_spec, hZfext_pos, hZfext_neg_mem⟩ :=
    bulk_forb_Zext_build hK hhyp hreg hband hgeom hoverlap hx0_pos hεL_pos hPf_ne hε_pm hAtilde_c hAtilde_eq
  exact ⟨εL', z_hi, Z_fext, hεL'_pos, hεL'_le, lt_trans hzlo_pos hzhi_gt, hZfext_spec, hZfext_pos,
    bulk_forb_Zext_cont hhyp hreg hband hgeom hoverlap hx0_pos hεL'_le hcA0_pos hzlo_pos hzhi_gt
      hε_pm hAtilde_c hA0_lb hZfext_spec hZfext_pos hZfext_neg_mem⟩

set_option maxHeartbeats 400000 in
/-- Step 7 of the forbidden away-from-turn analysis: joint continuity of `bulkWeberY`, uniform
lower bound `cH3 ≤ (4 u - Y^2) / (u - u_-)`, and uniform `C^3` local extensions on `S_forb`. -/
lemma bulk_forb_away_reg {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ x0 : ℝ}
    {η : Par × ℝ → ℝ → ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hx0_pos : 0 < x0) (_hx0_lt : x0 < min ((c + σ) / 32) (σ / 2))
    (hglue : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), |u - F.uMinus μ X| < x0 →
      bulkWeberY F μ X u = 2 * bulkRho F μ X + (u - F.uMinus μ X) * η (μ, X) (u - F.uMinus μ X))
    (hη_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => η q.1 q.2) ((K ×ˢ Icc Jlo Jhi) ×ˢ Ioo (-x0) x0)) :
    let P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi
    let S_forb : Set ((Par × ℝ) × ℝ) := {q | q ∈ P ×ˢ Icc 0 (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 2}
    ∃ cH3 M_forb : ℝ, 0 < cH3 ∧ 0 ≤ M_forb ∧
      ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkWeberY F q.1.1 q.1.2 q.2) S_forb ∧
      (∀ q ∈ S_forb, cH3 ≤ (4 * q.2 - bulkWeberY F q.1.1 q.1.2 q.2 ^ 2) / (q.2 - F.uMinus q.1.1 q.1.2)) ∧
      (∀ q ∈ S_forb, ∃ g : ℝ → ℝ,
        bulkWeberY F q.1.1 q.1.2 =ᶠ[𝓝[Icc 0 (c + σ)] q.2] g ∧
        ContDiffAt ℝ 3 g q.2 ∧
        ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), |iteratedDeriv k g q.2| ≤ M_forb) := by
  intro P S_forb
  have hP_comp : IsCompact P := hK.prod isCompact_Icc
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have hctop_pos : 0 < c + σ := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hum_c : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) P :=
    bulk_uMinus_continuousOn hhyp hreg2 hband hgeom hoverlap
  let P_forb : Set (Par × ℝ) := {p | p ∈ P ∧ x0 / 2 ≤ F.uMinus p.1 p.2}
  rcases P_forb.eq_empty_or_nonempty with hPf_emp | hPf_ne
  · have hS_emp : S_forb = ∅ := by
      ext q; simp only [S_forb, mem_ofPred_eq, mem_prod, mem_empty_iff_false, iff_false]
      rintro ⟨⟨hp, h0, _⟩, hle⟩
      have hpf : q.1 ∈ P_forb := ⟨hp, by linarith⟩
      exact Set.eq_empty_iff_forall_notMem.mp hPf_emp q.1 hpf
    exact ⟨1, 0, one_pos, le_rfl, by rw [hS_emp]; exact continuousOn_empty _,
      fun q hq => False.elim (by rw [hS_emp] at hq; exact hq),
      fun q hq => False.elim (by rw [hS_emp] at hq; exact hq)⟩
  obtain ⟨εL, hεL_pos, hεL_le, hε_pm, hε_c, hqEps_c, hqEps_pos, hAtilde_c, hAtilde_eq⟩ :=
    bulk_forb_Atilde_setup hK hhyp hreg hband hgeom hoverlap hx0_pos hglue hη_c
  obtain ⟨εL', z_hi, Z_fext, hεL'_pos, hεL'_le, hzhi_pos, hZfext_spec, hZfext_pos, hZfext_c⟩ :=
    bulk_forb_Zext_exists hK hhyp hreg hband hgeom hoverlap hx0_pos hεL_pos hPf_ne hε_pm hAtilde_c hAtilde_eq
  let a : ℝ := -((c + σ) / 16)
  have ⟨_, hExt_cd, hExt_c⟩ := bulkQExt_reg (Jlo := Jlo) (Jhi := Jhi) hhyp hreg hgeom
  let qEps : Par × ℝ → ℝ → ℝ := bulkForbQ F
  let gForb : Par × ℝ → ℝ → ℝ := bulkForbG F
  let Atilde : Par × ℝ → ℝ → ℝ := bulkForbAtilde F x0
  let ucut : Par × ℝ → ℝ := fun p => F.uMinus p.1 p.2 - x0 / 3
  let S_fext' : Set ((Par × ℝ) × ℝ) := {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ ucut q.1}
  have hε_sq : ∀ p ∈ P_forb, bulkEps F p.1 p.2 ^ 2 = 1 := fun p hp => by
    rcases hε_pm p hp with h | h <;> simp [h]
  have hucut_le : ∀ p ∈ P_forb, ucut p ≤ c + σ := fun p hp => by
    have hup := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp.1.1 hp.1.2
    simp only [ucut]; linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hx0_pos]
  -- Step 7: Uniform lower bound `cH3` and uniform `C^3` bounds on `S_forb`!
  have hS_forb_sub : S_forb ⊆ S_fext' := fun q hq =>
    ⟨⟨⟨hq.1.1, by linarith [hq.1.2.1, hq.2]⟩, by linarith [hq.1.2.1], hq.1.2.2⟩,
      by simp only [ucut]; linarith [hq.2]⟩
  have hS_forb_comp : IsCompact S_forb := by
    have hDom : IsCompact (P ×ˢ Icc 0 (c + σ)) := hP_comp.prod isCompact_Icc
    have : CompactSpace ↑(P ×ˢ Icc 0 (c + σ)) := isCompact_iff_compactSpace.mp hDom
    have hcl : IsClosed {q : ↑(P ×ˢ Icc 0 (c + σ)) | q.1.2 ≤ F.uMinus q.1.1.1 q.1.1.2 - x0 / 2} :=
      isClosed_le (continuous_snd.comp continuous_subtype_val)
        (((hum_c.comp continuous_fst.continuousOn
          (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ P ×ˢ Icc 0 (c + σ)) => hq.1)).sub continuousOn_const).domRestrict)
    have heq : S_forb = Subtype.val '' {q : ↑(P ×ˢ Icc 0 (c + σ)) | q.1.2 ≤ F.uMinus q.1.1.1 q.1.1.2 - x0 / 2} := by
      ext q; simp only [S_forb, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]; tauto
    rw [heq]; exact hcl.isCompact.image continuous_subtype_val
  rcases S_forb.eq_empty_or_nonempty with hSf_emp | hSf_ne
  · exact ⟨1, 0, one_pos, le_rfl, by rw [hSf_emp]; exact continuousOn_empty _,
      fun q hq => False.elim (by rw [hSf_emp] at hq; exact hq),
      fun q hq => False.elim (by rw [hSf_emp] at hq; exact hq)⟩
  have hY_eq_εZ : ∀ q ∈ S_forb, bulkWeberY F q.1.1 q.1.2 q.2 = bulkEps F q.1.1 q.1.2 * Z_fext q.1 q.2 := by
    intro q hq
    have hZeq := hZfext_pos q.1 (hS_forb_sub hq).1.1 q.2 ⟨hq.1.2.1, (hS_forb_sub hq).2⟩
    rw [hZeq, ← mul_assoc, ← sq, hε_sq q.1 (hS_forb_sub hq).1.1, one_mul]
  have hY_c_forb : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkWeberY F q.1.1 q.1.2 q.2) S_forb := by
    refine ((hε_c.comp continuous_fst.continuousOn (fun q hq => (hS_forb_sub hq).1.1)).mul
      (hZfext_c.mono hS_forb_sub)).congr fun q hq => hY_eq_εZ q hq
  have hHz_c : ContinuousOn (fun q : (Par × ℝ) × ℝ =>
      (4 * q.2 - bulkWeberY F q.1.1 q.1.2 q.2 ^ 2) / (q.2 - F.uMinus q.1.1 q.1.2)) S_forb := by
    refine ((continuousOn_const.mul continuousOn_snd).sub (hY_c_forb.pow 2)).div
      (continuousOn_snd.sub (hum_c.comp continuous_fst.continuousOn (fun q hq => hq.1.1))) ?_
    intro q hq; exact (by linarith [hq.2] : q.2 - F.uMinus q.1.1 q.1.2 < 0).ne
  obtain ⟨qH, hqH, hmin_H⟩ := hS_forb_comp.exists_isMinOn hSf_ne hHz_c
  let cH3 : ℝ := (4 * qH.2 - bulkWeberY F qH.1.1 qH.1.2 qH.2 ^ 2) / (qH.2 - F.uMinus qH.1.1 qH.1.2)
  have hcH3_pos : 0 < cH3 := by
    have hsp := hZfext_spec qH (hS_forb_sub hqH)
    have hYsq : bulkWeberY F qH.1.1 qH.1.2 qH.2 ^ 2 = Z_fext qH.1 qH.2 ^ 2 := by
      rw [hY_eq_εZ qH hqH, mul_pow, hε_sq qH.1 (hS_forb_sub hqH).1.1, one_mul]
    have hnum : 4 * qH.2 - bulkWeberY F qH.1.1 qH.1.2 qH.2 ^ 2 < 0 := by rw [hYsq]; linarith [hsp.2.1]
    have hden : qH.2 - F.uMinus qH.1.1 qH.1.2 < 0 := by linarith [hqH.2]
    exact div_pos_of_neg_of_neg hnum hden
  have hcH3_lb : ∀ q ∈ S_forb, cH3 ≤ (4 * q.2 - bulkWeberY F q.1.1 q.1.2 q.2 ^ 2) / (q.2 - F.uMinus q.1.1 q.1.2) :=
    fun q hq => isMinOn_iff.mp hmin_H q hq
  -- Uniform `C^3` bounds via `implicit_deriv_bounds_three` on `Ftilde u (Z_fext p u) = Atilde p u`!
  let U_F : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ 4 * p.1 < p.2 ^ 2}
  have hUF_open : IsOpen U_F :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ => 4 * p.1)
        (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 ^ 2))
  let K_F : Set (ℝ × ℝ) := (fun q : (Par × ℝ) × ℝ => (q.2, Z_fext q.1 q.2)) '' S_forb
  have hKF_comp : IsCompact K_F := hS_forb_comp.image_of_continuousOn (continuousOn_snd.prodMk (hZfext_c.mono hS_forb_sub))
  have hKF_sub : K_F ⊆ U_F := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(hZfext_spec q (hS_forb_sub hq)).1, (hZfext_spec q (hS_forb_sub hq)).2.1⟩
  obtain ⟨M_F, hMF_nn, hMF_bd⟩ := exists_uniform_iteratedFDeriv_bound_2d hUF_open hKF_comp hKF_sub Ftilde_contDiffOn3
  have h4_lb : ∀ q ∈ S_forb, cH3 * (x0 / 2) ≤ Z_fext q.1 q.2 ^ 2 - 4 * q.2 := by
    intro q hq
    have h1 := hcH3_lb q hq
    have hYsq : bulkWeberY F q.1.1 q.1.2 q.2 ^ 2 = Z_fext q.1 q.2 ^ 2 := by
      rw [hY_eq_εZ q hq, mul_pow, hε_sq q.1 (hS_forb_sub hq).1.1, one_mul]
    rw [hYsq] at h1
    have hrew : (4 * q.2 - Z_fext q.1 q.2 ^ 2) / (q.2 - F.uMinus q.1.1 q.1.2) =
        (Z_fext q.1 q.2 ^ 2 - 4 * q.2) / (F.uMinus q.1.1 q.1.2 - q.2) := by
      have hne : q.2 - F.uMinus q.1.1 q.1.2 ≠ 0 := (by linarith [hq.2] : q.2 - F.uMinus q.1.1 q.1.2 < 0).ne
      have hne' : F.uMinus q.1.1 q.1.2 - q.2 ≠ 0 := by linarith [hq.2]
      field_simp; ring
    rw [hrew, le_div_iff₀ (by linarith [hq.2] : 0 < F.uMinus q.1.1 q.1.2 - q.2)] at h1
    nlinarith only [h1, hq.2, hcH3_pos]
  let c_F : ℝ := (1 / 2) * Real.sqrt (cH3 * (x0 / 2))
  have hcF_pos : 0 < c_F := by positivity
  -- Uniform `C^3` bounds on `Atilde` (i.e. `C^2` bounds on `gForb = L_forb (u, qEps u)`) at `S_forb`!
  let K_g : Set (ℝ × ℝ) := (fun q : (Par × ℝ) × ℝ => (q.2, qEps q.1 q.2)) '' S_forb
  have hKg_comp : IsCompact K_g := hS_forb_comp.image_of_continuousOn
    (continuousOn_snd.prodMk (hqEps_c.mono fun q hq => ⟨(hS_forb_sub hq).1.1, by linarith [hq.1.2.1, hctop_pos], hq.1.2.2⟩))
  have hKg_sub : K_g ⊆ U_F := by
    rintro _ ⟨q, hq, rfl⟩
    exact hqEps_pos q.1 (hS_forb_sub hq).1.1 q.2 ⟨by linarith [hq.1.2.1], (hS_forb_sub hq).2⟩
  obtain ⟨M_gL, hMgL_nn, hMgL_bd⟩ := exists_uniform_iteratedFDeriv_bound_2d hUF_open hKg_comp hKg_sub
    log_add_sqrt_sub_four_contDiffOn3
  -- Uniform bound `M_q` on `|iteratedDerivWithin k (bulkQExt) (Icc a (c+σ)) u|` for `k ∈ {1,2,3}` on `S_forb`
  have hMq_ex : ∃ M_q : ℝ, 0 ≤ M_q ∧ ∀ k ∈ ({1, 2, 3} : Finset ℕ), ∀ q ∈ S_forb,
      |iteratedDerivWithin k (bulkQExt F q.1.1 q.1.2) (Icc a (c + σ)) q.2| ≤ M_q := by
    have hsub : S_forb ⊆ P ×ˢ Icc a (c + σ) := fun q hq => ⟨hq.1.1, by simp only [a]; linarith [hq.1.2.1], hq.1.2.2⟩
    have hk : ∀ k ≤ 3, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ q ∈ S_forb,
        |iteratedDerivWithin k (bulkQExt F q.1.1 q.1.2) (Icc a (c + σ)) q.2| ≤ Ck := by
      intro k hk
      obtain ⟨q0, _, hmax⟩ := hS_forb_comp.exists_isMaxOn hSf_ne ((hExt_c k (by omega)).mono hsub).abs
      exact ⟨|iteratedDerivWithin k (bulkQExt F q0.1.1 q0.1.2) (Icc a (c + σ)) q0.2|,
        abs_nonneg _, fun q hq => isMaxOn_iff.mp hmax q hq⟩
    obtain ⟨C1, hC1, hb1⟩ := hk 1 (by omega)
    obtain ⟨C2, _, hb2⟩ := hk 2 (by omega)
    obtain ⟨C3, _, hb3⟩ := hk 3 (by omega)
    refine ⟨max C1 (max C2 C3), le_trans hC1 (le_max_left _ _), fun k hk q hq => ?_⟩
    fin_cases hk
    · exact (hb1 q hq).trans (le_max_left _ _)
    · exact (hb2 q hq).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact (hb3 q hq).trans (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨M_q, hMq_nn, hMq_bd⟩ := hMq_ex
  let M_R : ℝ := max (1 / 2 + M_gL) (max (M_gL * (1 + M_q)) (M_gL * (1 + M_q) ^ 2 + M_gL * M_q))
  have hMR_nn : 0 ≤ M_R := le_trans (by positivity) (le_max_left _ _)
  let B1 : ℝ := (M_R + M_F) / c_F
  have hB1_nn : 0 ≤ B1 := by positivity
  let B2 : ℝ := (M_R + M_F * (1 + B1) ^ 2) / c_F
  let B3 : ℝ := (M_R + M_F * (1 + B1) ^ 3 + 3 * M_F * (1 + B1) * B2) / c_F
  let M_forb : ℝ := max (max z_hi B1) (max B2 B3)
  have hMforb_nn : 0 ≤ M_forb := le_trans hzhi_pos.le (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨cH3, M_forb, hcH3_pos, hMforb_nn, hY_c_forb, hcH3_lb, fun q hq => ?_⟩
  let g_loc : ℝ → ℝ := fun u => bulkEps F q.1.1 q.1.2 * Z_fext q.1 u
  refine ⟨g_loc, ?_, ?_⟩
  · -- `bulkWeberY =ᶠ[𝓝[Icc 0 (c + σ)] q.2] g_loc`
    have hopen : IsOpen {v : ℝ | v < ucut q.1} := isOpen_lt continuous_id continuous_const
    have hmem : q.2 ∈ {v : ℝ | v < ucut q.1} := show q.2 < ucut q.1 by simp only [ucut]; linarith [hq.2]
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with v hv hvI
    have hZeq := hZfext_pos q.1 (hS_forb_sub hq).1.1 v ⟨hvI.1, hv.le⟩
    simp only [g_loc, hZeq]
    rw [← mul_assoc, ← sq, hε_sq q.1 (hS_forb_sub hq).1.1, one_mul]
  · -- Prove `ContDiffAt ℝ 3 (Z_fext q.1) q.2` and bounds `≤ M_forb`, then multiply by `bulkEps = ±1`!
    let I_open : Set ℝ := Ioo (-εL') (ucut q.1)
    have hq2_I : q.2 ∈ I_open := ⟨by linarith [hq.1.2.1], by simp only [ucut]; linarith [hq.2]⟩
    have hI_sub : ∀ s ∈ I_open, (q.1, s) ∈ S_fext' := fun s hs =>
      ⟨⟨(hS_forb_sub hq).1.1, hs.1.le, hs.2.le.trans (hucut_le q.1 (hS_forb_sub hq).1.1)⟩, hs.2.le⟩
    have hF_cd : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => Ftilde p.1 p.2) (q.2, Z_fext q.1 q.2) :=
      Ftilde_contDiffOn3.contDiffAt (hUF_open.mem_nhds (hKF_sub ⟨q, hq, rfl⟩))
    have hZ_contAt : ContinuousAt (Z_fext q.1) q.2 :=
      (hZfext_c.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => hI_sub s hs)).continuousAt
        (isOpen_Ioo.mem_nhds hq2_I)
    have hsol_ev : ∀ᶠ s in 𝓝 q.2, Ftilde s (Z_fext q.1 s) = Atilde q.1 s := by
      filter_upwards [isOpen_Ioo.mem_nhds hq2_I] with s hs
      exact (hZfext_spec (q.1, s) (hI_sub s hs)).2.2.2
    have hLy_lb : c_F ≤ |deriv (fun w => Ftilde q.2 w) (Z_fext q.1 q.2)| := by
      have hsp := hZfext_spec q (hS_forb_sub hq)
      rw [(hasDerivAt_Ftilde_z hsp.1 hsp.2.1).deriv, abs_of_nonneg (by positivity)]
      have hge := h4_lb q hq
      simp only [c_F]; gcongr
    -- `Atilde q.1` has derivative `-(1/2) - gForb q.1 s` on `I_open`!
    have hqEps_cd_I : ContDiffOn ℝ 4 (qEps q.1) I_open :=
      contDiffOn_const.mul ((hExt_cd q.1.1 hq.1.1.1 q.1.2 hq.1.1.2).mono fun s hs =>
        ⟨by linarith [hs.1, hεL'_le, hεL_le], hs.2.le.trans (hucut_le q.1 (hS_forb_sub hq).1.1)⟩)
    have hgForb_cd : ContDiffOn ℝ 3 (gForb q.1) I_open := by
      change ContDiffOn ℝ 3 ((fun p : ℝ × ℝ => Real.log (p.2 + Real.sqrt (p.2 ^ 2 - 4 * p.1)) - Real.log 2) ∘
        fun s => (s, qEps q.1 s)) I_open
      refine log_add_sqrt_sub_four_contDiffOn3.comp (contDiffOn_id.prodMk (hqEps_cd_I.of_le (by decide))) ?_
      intro s hs
      exact hqEps_pos q.1 (hS_forb_sub hq).1.1 s ⟨by linarith [hs.1, hεL'_le], hs.2.le⟩
    have hA_deriv : ∀ s ∈ I_open, HasDerivAt (Atilde q.1) (-(1 / 2) - gForb q.1 s) s := by
      intro s hs
      have hcont_g : ContinuousOn (gForb q.1) (Icc (-εL') (ucut q.1)) := by
        have hq_c1 : ContinuousOn (qEps q.1) (Icc (-εL') (ucut q.1)) :=
          hqEps_c.comp (continuousOn_const.prodMk continuousOn_id) fun v hv =>
            ⟨(hS_forb_sub hq).1.1, by simp only [id_eq]; linarith [hv.1, hεL'_le, hεL_le], hv.2.trans (hucut_le q.1 (hS_forb_sub hq).1.1)⟩
        refine log_add_sqrt_sub_four_contDiffOn3.continuousOn.comp (continuousOn_id.prodMk hq_c1) ?_
        intro v hv; exact hqEps_pos q.1 (hS_forb_sub hq).1.1 v ⟨by linarith [hv.1, hεL'_le], hv.2⟩
      have hint_s : IntervalIntegrable (gForb q.1) volume s (ucut q.1) :=
        (hcont_g.mono (Icc_subset_Icc hs.1.le le_rfl)).intervalIntegrable_of_Icc hs.2.le
      have hd_int : HasDerivAt (fun v => ∫ w in v..(ucut q.1), gForb q.1 w) (-gForb q.1 s) s := by
        have hrew : (fun v => ∫ w in v..(ucut q.1), gForb q.1 w) = fun v => -(∫ w in (ucut q.1)..v, gForb q.1 w) := by
          ext v; exact intervalIntegral.integral_symm (ucut q.1) v
        rw [hrew]
        exact (intervalIntegral.integral_hasDerivAt_right hint_s.symm
          ((hgForb_cd.continuousOn).stronglyMeasurableAtFilter isOpen_Ioo s hs)
          ((hgForb_cd.continuousOn).continuousAt (isOpen_Ioo.mem_nhds hs))).neg
      have hd_lin : HasDerivAt (fun v =>
          Fmod (ucut q.1) (bulkEps F q.1.1 q.1.2 * bulkWeberY F q.1.1 q.1.2 (ucut q.1)) -
          (1 / 2) * (ucut q.1 * Real.log (ucut q.1)) + (1 / 2) * (ucut q.1 - v)) (-(1 / 2)) s := by
        have h := (hasDerivAt_const s (Fmod (ucut q.1) (bulkEps F q.1.1 q.1.2 * bulkWeberY F q.1.1 q.1.2 (ucut q.1)) -
          (1 / 2) * (ucut q.1 * Real.log (ucut q.1)))).add
          (((hasDerivAt_const s (ucut q.1)).sub (hasDerivAt_id' s)).const_mul (1 / 2))
        refine h.congr_deriv ?_; ring
      exact (hd_lin.add hd_int).congr_deriv (by ring)
    have hA_cd : ContDiffAt ℝ 3 (Atilde q.1) q.2 := by
      have hcd_on : ContDiffOn ℝ 3 (Atilde q.1) I_open := by
        rw [show (3 : WithTop ℕ∞) = (2 : ℕ∞) + 1 by rfl, contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
        refine ⟨fun s hs => (hA_deriv s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
        refine ((contDiffOn_const (c := -(1 / 2 : ℝ))).sub (hgForb_cd.of_le (by decide))).congr fun s hs => ?_
        rw [derivWithin_of_isOpen isOpen_Ioo hs, (hA_deriv s hs).deriv]
      exact hcd_on.contDiffAt (isOpen_Ioo.mem_nhds hq2_I)
    have hA_bd : ∀ k ∈ ({1, 2, 3} : Finset ℕ), |iteratedDeriv k (Atilde q.1) q.2| ≤ M_R := by
      have hdev : deriv (Atilde q.1) =ᶠ[𝓝 q.2] fun s => -(1 / 2) - gForb q.1 s := by
        filter_upwards [isOpen_Ioo.mem_nhds hq2_I] with s hs
        exact (hA_deriv s hs).deriv
      have hqEps_cd_at : ContDiffAt ℝ 3 (qEps q.1) q.2 :=
        (hqEps_cd_I.of_le (by decide)).contDiffAt (isOpen_Ioo.mem_nhds hq2_I)
      have hqEps_bd_at : ∀ j ∈ ({1, 2, 3} : Finset ℕ), |iteratedDeriv j (qEps q.1) q.2| ≤ M_q := by
        intro j hj
        have hq2_ioo : q.2 ∈ Ioo a (c + σ) := ⟨by simp only [a]; linarith [hq.1.2.1], by linarith [hq.2, hucut_le q.1 (hS_forb_sub hq).1.1, show ucut q.1 = F.uMinus q.1.1 q.1.2 - x0 / 3 from rfl]⟩
        have heq_iter : ∀ n : ℕ, ∀ v ∈ Ioo a (c + σ),
            iteratedDeriv n (bulkQExt F q.1.1 q.1.2) v =
              iteratedDerivWithin n (bulkQExt F q.1.1 q.1.2) (Icc a (c + σ)) v := by
          intro n
          induction n with
          | zero => intro v _; simp [iteratedDeriv_zero, iteratedDerivWithin_zero]
          | succ m ih =>
            intro v hv
            rw [iteratedDeriv_succ, iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Icc_mem_nhds hv.1 hv.2)]
            exact Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hv) ih)
        have hconst_mul : iteratedDeriv j (qEps q.1) q.2 = bulkEps F q.1.1 q.1.2 * iteratedDeriv j (bulkQExt F q.1.1 q.1.2) q.2 := by
          change iteratedDeriv j (fun x => bulkEps F q.1.1 q.1.2 * bulkQExt F q.1.1 q.1.2 x) q.2 = _
          exact iteratedDeriv_const_mul_field (n := j) (x := q.2) (bulkEps F q.1.1 q.1.2) (bulkQExt F q.1.1 q.1.2)
        rw [hconst_mul, abs_mul]
        rcases hε_pm q.1 (hS_forb_sub hq).1.1 with hε | hε <;> simp only [hε, abs_one, abs_neg, one_mul]
        · rw [heq_iter j q.2 hq2_ioo]; exact hMq_bd j hj q hq
        · rw [heq_iter j q.2 hq2_ioo]; exact hMq_bd j hj q hq
      have ⟨hgb1, hgb2, _⟩ := comp3_deriv_bounds
        (log_add_sqrt_sub_four_contDiffOn3.contDiffAt (hUF_open.mem_nhds (hKg_sub ⟨q, hq, rfl⟩)))
        hqEps_cd_at (fun j hj => hMgL_bd j (by fin_cases hj <;> omega) _ ⟨q, hq, rfl⟩) hqEps_bd_at
      intro k hk
      fin_cases hk
      · rw [iteratedDeriv_one, hdev.self_of_nhds]
        have hg0 : |gForb q.1 q.2| ≤ M_gL := by
          have := hMgL_bd 0 (by omega) _ ⟨q, hq, rfl⟩
          simpa only [gForb, bulkForbG, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this
        have htri : |-(1 / 2) - gForb q.1 q.2| ≤ 1 / 2 + |gForb q.1 q.2| := by
          have := abs_sub (-(1 / 2 : ℝ)) (gForb q.1 q.2)
          simpa [abs_neg] using this
        exact (htri.trans (by linarith)).trans (le_max_left _ _)
      · rw [iteratedDeriv_succ, iteratedDeriv_one, hdev.deriv_eq]
        have hd_sub : deriv (fun s => -(1 / 2) - gForb q.1 s) q.2 = -deriv (gForb q.1) q.2 := by
          have hdg := ((hgForb_cd.differentiableOn (by decide) q.2 hq2_I).differentiableAt (isOpen_Ioo.mem_nhds hq2_I)).hasDerivAt
          have h : HasDerivAt (fun s => -(1 / 2) - gForb q.1 s) (-deriv (gForb q.1) q.2) q.2 := by
            simpa only [zero_sub] using (hasDerivAt_const q.2 (-(1 / 2 : ℝ))).fun_sub hdg
          exact h.deriv
        rw [hd_sub, abs_neg]
        exact hgb1.trans (le_trans (le_max_left _ _) (le_max_right _ _))
      · rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hdev.deriv.deriv_eq]
        have hdev2 : deriv (fun s => -(1 / 2) - gForb q.1 s) =ᶠ[𝓝 q.2] fun s => -deriv (gForb q.1) s := by
          filter_upwards [isOpen_Ioo.mem_nhds hq2_I] with s hs
          have hdg := ((hgForb_cd.differentiableOn (by decide) s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
          have h : HasDerivAt (fun v => -(1 / 2) - gForb q.1 v) (-deriv (gForb q.1) s) s := by
            simpa only [zero_sub] using (hasDerivAt_const s (-(1 / 2 : ℝ))).fun_sub hdg
          exact h.deriv
        have hd_g' : DifferentiableAt ℝ (deriv (gForb q.1)) q.2 := by
          have h1 : ContDiffOn ℝ 2 (derivWithin (gForb q.1) I_open) I_open :=
            hgForb_cd.derivWithin isOpen_Ioo.uniqueDiffOn (by decide)
          have h2 : ContDiffAt ℝ 2 (deriv (gForb q.1)) q.2 :=
            (h1.contDiffAt (isOpen_Ioo.mem_nhds hq2_I)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hq2_I) fun s hs =>
                (derivWithin_of_isOpen isOpen_Ioo hs).symm)
          exact h2.differentiableAt (by decide)
        have hneg : deriv (fun s => -deriv (gForb q.1) s) q.2 = -deriv (deriv (gForb q.1)) q.2 :=
          hd_g'.hasDerivAt.neg.deriv
        rw [hdev2.deriv_eq, hneg, abs_neg]
        rw [show deriv (deriv (gForb q.1)) q.2 = iteratedDeriv 2 (gForb q.1) q.2 by rw [iteratedDeriv_succ, iteratedDeriv_one]]
        exact hgb2.trans (le_trans (le_max_right _ _) (le_max_right _ _))
    have ⟨hcd_at, hd1, hd2, hd3⟩ := implicit_deriv_bounds_three hcF_pos hF_cd hA_cd rfl hZ_contAt hsol_ev hLy_lb
      (fun j hj => hMF_bd j (by fin_cases hj <;> omega) _ ⟨q, hq, rfl⟩) hA_bd
    have hd2' : |iteratedDeriv 2 (Z_fext q.1) q.2| ≤ B2 := by
      refine hd2.trans (div_le_div_of_nonneg_right ?_ hcF_pos.le)
      have hsq : (1 + |deriv (Z_fext q.1) q.2|) ^ 2 ≤ (1 + B1) ^ 2 := by
        nlinarith only [hd1, abs_nonneg (deriv (Z_fext q.1) q.2), hB1_nn]
      nlinarith only [hMF_nn, hsq]
    have hd3' : |iteratedDeriv 3 (Z_fext q.1) q.2| ≤ B3 := by
      refine hd3.trans (div_le_div_of_nonneg_right ?_ hcF_pos.le)
      have hcu : (1 + |deriv (Z_fext q.1) q.2|) ^ 3 ≤ (1 + B1) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hd1]) 3
      have hm1 : M_F * (1 + |deriv (Z_fext q.1) q.2|) ^ 3 ≤ M_F * (1 + B1) ^ 3 :=
        mul_le_mul_of_nonneg_left hcu hMF_nn
      have hm2 : 3 * M_F * (1 + |deriv (Z_fext q.1) q.2|) * |iteratedDeriv 2 (Z_fext q.1) q.2| ≤
          3 * M_F * (1 + B1) * B2 := by
        have h12 : (1 + |deriv (Z_fext q.1) q.2|) * |iteratedDeriv 2 (Z_fext q.1) q.2| ≤ (1 + B1) * B2 :=
          mul_le_mul (by linarith only [hd1]) hd2' (abs_nonneg _) (by positivity)
        nlinarith only [hMF_nn, h12]
      linarith only [hm1, hm2]
    refine ⟨contDiffAt_const.mul hcd_at, fun k hk => ?_⟩
    have hcm : iteratedDeriv k g_loc q.2 = bulkEps F q.1.1 q.1.2 * iteratedDeriv k (Z_fext q.1) q.2 := by
      simpa only [g_loc] using iteratedDeriv_const_mul_field (n := k) (x := q.2) (bulkEps F q.1.1 q.1.2) (Z_fext q.1)
    rw [hcm, abs_mul]
    have habs_ε : |bulkEps F q.1.1 q.1.2| = 1 := by
      rcases hε_pm q.1 (hS_forb_sub hq).1.1 with h | h <;> simp [h]
    rw [habs_ε, one_mul]
    fin_cases hk
    · rw [iteratedDeriv_zero]
      have hsp := hZfext_spec q (hS_forb_sub hq)
      rw [abs_of_pos hsp.1]
      exact hsp.2.2.1.trans (le_trans (le_max_left _ _) (le_max_left _ _))
    · rw [iteratedDeriv_one]; exact hd1.trans (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact hd2'.trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact hd3'.trans (le_trans (le_max_right _ _) (le_max_right _ _))

end BulkForb

end FormalResearch.JacobiEigenvectors.Charts
