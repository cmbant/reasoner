module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidShell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4LowShell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4First

/-!
# FIVE-U assembly A4: `e8cell : E8cell`

`E8cell` is `UniformEstBuf` of `E8cellFirst ∧ E8cellLow ∧ E8cellMid`; the three shells `e8cellFirst`, `e8cellLow`, `e8cellMid` are merged by
`UniformEstBuf.and`, which needs every conjunct monotone in `(C, C')`.  `First` and `Low` are of the form `C⁻¹ · (nonneg) ≤ Re W`; `Mid` is
`X (1 - cellRelErr C C') ≤ Re W` with `X ≥ 0` on the guards (`|a_1| + d ≤ v`, `0 ≤ coshm1`, `n > n_0 ≥ 2` so `v > 0`) and
`cellRelErr` monotone in `(C, C')` (its brackets are `≥ 0`).  Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell8

open FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm UpperDesign UpperE8

/-- The datum form of `E8cell` (`E8cellFirstOf`, `E8cellLowOf`, `E8cellMidOf` over `Dt : UpperDatum`). -/
def E8cellOf (Dt : OuterStrip.UpperDatum) : ℝ → ℝ → ℝ → UpperParams → ℝ → ℝ → Prop := fun rs C C' P c d =>
  UpperA4First.E8cellFirstOf Dt rs C C' P c d ∧ UpperA4LowShell.E8cellLowOf Dt rs C C' P c d ∧
    UpperA4MidShell.E8cellMidOf Dt rs C C' P c d

lemma first_mono : ∀ rs C C' D D' (P : UpperParams) c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8cellFirst rs C C' P c d → E8cellFirst rs D D' P c d := by
  intro rs C C' D D' P c d hc hC hCD hC' hCD' h v hv1 hv2
  have h1 := h v hv1 hv2
  have h0 : 0 ≤ v - |airyZero 1| - d := by linarith only [hv1]
  have : D⁻¹ ≤ C⁻¹ := inv_anti₀ (by linarith only [hC]) hCD
  exact le_trans (mul_le_mul_of_nonneg_right this h0) h1

lemma low_mono : ∀ rs C C' D D' (P : UpperParams) c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8cellLow rs C C' P c d → E8cellLow rs D D' P c d := by
  intro rs C C' D D' P c d hc hC hCD hC' hCD' h n hn2 hnn0 v hv
  have h1 := h n hn2 hnn0 v hv
  have hc0 : 0 < c := by linarith only [hc]
  have hM : 0 ≤ P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c := by
    have := UpperE1.delta_nonneg P.toCutoffParams hc
    have := Real.rpow_nonneg hc0.le (-(1 / 3) : ℝ)
    positivity
  have hn0 : (0 : ℝ) ≤ P.n0 := Nat.cast_nonneg _
  have : D⁻¹ ≤ C⁻¹ := inv_anti₀ (by linarith only [hC]) hCD
  refine le_trans ?_ h1
  have e1 : D⁻¹ / (P.n0 : ℝ) ≤ C⁻¹ / (P.n0 : ℝ) := div_le_div_of_nonneg_right this hn0
  exact mul_le_mul_of_nonneg_right e1 hM

lemma mid_mono : ∀ rs C C' D D' (P : UpperParams) c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8cellMid rs C C' P c d → E8cellMid rs D D' P c d := by
  intro rs C C' D D' P c d hc hC hCD hC' hCD' h n hn hnN v hv hpref hcosh
  have h1 := h n hn hnN v hv hpref hcosh
  have hc0 : 0 < c := by linarith only [hc]
  have hn2 : 2 ≤ n := by have := P.two_le_n0; omega
  have hn0r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnn0r : (P.n0 : ℝ) < n := by exact_mod_cast hn
  have hmn : 0 < (n : ℝ) - P.n0 := by linarith only [hnn0r]
  have hvpos : 0 < v := by
    obtain ⟨h1, -⟩ := hv
    have : 0 < |airyZero (n - 1)| := abs_pos.2 (airyZero_neg (n - 1)).ne
    have : 0 < |airyZero n| := abs_pos.2 (airyZero_neg n).ne
    linarith only [h1, ‹0 < |airyZero (n - 1)|›, this]
  have hX : 0 ≤ airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
      1 / 2 * AbaseWtip d v * coshm1 P c n := by
    have h0 : 0 ≤ v - |airyZero 1| - d := by linarith only [hpref]
    have hpref0 : 0 ≤ (v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2 := by positivity
    have : 0 ≤ AbaseWtip d v := by unfold AbaseWtip; positivity
    positivity
  have hlam := lam_pos' hc0
  have hε0 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.2 hc0.le) (Real.log_nonneg hc)
  have hbr : 0 ≤ (n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
      lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
    positivity
  have hq : 0 ≤ c⁻¹ * Real.log c / (|(n : ℝ) - Nsplit P.toCutoffParams c| + 1) := by positivity
  have hle : cellRelErr C C' P c n v ≤ cellRelErr D D' P c n v := by
    unfold cellRelErr
    have := mul_le_mul hCD le_rfl hbr (by linarith only [hC, hCD])
    have := mul_le_mul hCD' le_rfl hq (by linarith only [hC', hCD'])
    linarith only [‹C * _ ≤ D * _›, this]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hX) h1
  linarith only [hle]


lemma first_monoOf (Dt : OuterStrip.UpperDatum) : ∀ rs C C' D D' (P : UpperParams) c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    UpperA4First.E8cellFirstOf Dt rs C C' P c d → UpperA4First.E8cellFirstOf Dt rs D D' P c d := by
  intro rs C C' D D' P c d hc hC hCD hC' hCD' h v hv1 hv2
  have h1 := h v hv1 hv2
  have h0 : 0 ≤ v - |airyZero 1| - d := by linarith only [hv1]
  have : D⁻¹ ≤ C⁻¹ := inv_anti₀ (by linarith only [hC]) hCD
  exact le_trans (mul_le_mul_of_nonneg_right this h0) h1

lemma low_monoOf (Dt : OuterStrip.UpperDatum) : ∀ rs C C' D D' (P : UpperParams) c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    UpperA4LowShell.E8cellLowOf Dt rs C C' P c d → UpperA4LowShell.E8cellLowOf Dt rs D D' P c d := by
  intro rs C C' D D' P c d hc hC hCD hC' hCD' h n hn2 hnn0 v hv
  have h1 := h n hn2 hnn0 v hv
  have hc0 : 0 < c := by linarith only [hc]
  have hM : 0 ≤ P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c := by
    have := UpperE1.delta_nonneg P.toCutoffParams hc
    have := Real.rpow_nonneg hc0.le (-(1 / 3) : ℝ)
    positivity
  have hn0 : (0 : ℝ) ≤ P.n0 := Nat.cast_nonneg _
  have : D⁻¹ ≤ C⁻¹ := inv_anti₀ (by linarith only [hC]) hCD
  refine le_trans ?_ h1
  have e1 : D⁻¹ / (P.n0 : ℝ) ≤ C⁻¹ / (P.n0 : ℝ) := div_le_div_of_nonneg_right this hn0
  exact mul_le_mul_of_nonneg_right e1 hM

lemma mid_monoOf (Dt : OuterStrip.UpperDatum) : ∀ rs C C' D D' (P : UpperParams) c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    UpperA4MidShell.E8cellMidOf Dt rs C C' P c d → UpperA4MidShell.E8cellMidOf Dt rs D D' P c d := by
  intro rs C C' D D' P c d hc hC hCD hC' hCD' h n hn hnN v hv hpref hcosh
  have h1 := h n hn hnN v hv hpref hcosh
  have hc0 : 0 < c := by linarith only [hc]
  have hn2 : 2 ≤ n := by have := P.two_le_n0; omega
  have hn0r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnn0r : (P.n0 : ℝ) < n := by exact_mod_cast hn
  have hmn : 0 < (n : ℝ) - P.n0 := by linarith only [hnn0r]
  have hvpos : 0 < v := by
    obtain ⟨h1, -⟩ := hv
    have : 0 < |airyZero (n - 1)| := abs_pos.2 (airyZero_neg (n - 1)).ne
    have : 0 < |airyZero n| := abs_pos.2 (airyZero_neg n).ne
    linarith only [h1, ‹0 < |airyZero (n - 1)|›, this]
  have hX : 0 ≤ airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
      1 / 2 * AbaseWtip d v * OuterStrip.coshm1Of Dt P c n := by
    have h0 : 0 ≤ v - |airyZero 1| - d := by linarith only [hpref]
    have hpref0 : 0 ≤ (v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2 := by positivity
    have : 0 ≤ AbaseWtip d v := by unfold AbaseWtip; positivity
    positivity
  have hlam := lam_pos' hc0
  have hε0 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.2 hc0.le) (Real.log_nonneg hc)
  have hbr : 0 ≤ (n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
      lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
    positivity
  have hq : 0 ≤ c⁻¹ * Real.log c / (|(n : ℝ) - Nsplit P.toCutoffParams c| + 1) := by positivity
  have hle : cellRelErr C C' P c n v ≤ cellRelErr D D' P c n v := by
    unfold cellRelErr
    have := mul_le_mul hCD le_rfl hbr (by linarith only [hC, hCD])
    have := mul_le_mul hCD' le_rfl hq (by linarith only [hC', hCD'])
    linarith only [‹C * _ ≤ D * _›, this]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hX) h1
  linarith only [hle]


/-- **`e8cellOf`**: the datum form of `e8cell`, assembled from `e8cellFirstOf`, `e8cellLowOf` and `e8cellMidOf` over `Dt`. -/
theorem e8cellOf (Dt : OuterStrip.UpperDatum) : UniformEstBuf (E8cellOf Dt) :=
  UniformEstBuf.and (UpperA4First.e8cellFirstOf Dt)
    (UniformEstBuf.and (UpperA4LowShell.e8cellLowOf Dt) (UpperA4MidShell.e8cellMidOf Dt)
      (fun rs C C' D D' P c d => low_monoOf Dt rs C C' D D' P c d)
      (fun rs C C' D D' P c d => mid_monoOf Dt rs C C' D D' P c d))
    (fun rs C C' D D' P c d => first_monoOf Dt rs C C' D D' P c d)
    (fun rs C C' D D' P c d hc hC hCD hC' hCD' h =>
      ⟨low_monoOf Dt rs C C' D D' P c d hc hC hCD hC' hCD' h.1, mid_monoOf Dt rs C C' D D' P c d hc hC hCD hC' hCD' h.2⟩)

/-- **`E8cell`**: the pointwise cell floor of the Region-I window. -/
theorem e8cell : E8cell :=
  UniformEstBuf.and UpperA4First.e8cellFirst
    (UniformEstBuf.and UpperA4LowShell.e8cellLow UpperA4MidShell.e8cellMid
      (fun rs C C' D D' P c d => low_mono rs C C' D D' P c d)
      (fun rs C C' D D' P c d => mid_mono rs C C' D D' P c d))
    (fun rs C C' D D' P c d => first_mono rs C C' D D' P c d)
    (fun rs C C' D D' P c d hc hC hCD hC' hCD' h =>
      ⟨low_mono rs C C' D D' P c d hc hC hCD hC' hCD' h.1, mid_mono rs C C' D D' P c d hc hC hCD hC' hCD' h.2⟩)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell8.e8cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cell

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell8.e8cellOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cellOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell8
