module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE5Strip
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE5Decay
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE5Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final

/-!
# FIVE-U package E5 (Lemma C11 (3), `cts:upper-design`): decay, continuity and strip continuation of `h_0`, `ĥ_0`

`e5 : E1 → E2 → E5Tail → E5`.  Everything in `E5` is proved from `E1`, `E2` (through `e3_clause1`) and the real-axis tail of
`h_0` itself, `E5Tail`:

* strip continuation, continuity of `h`, `ĥ`, `DecayBound` for both, and the decay of `ĥ_0` for `x ≥ x_split`
  (`ĥ_0 e^{c'L} = hankelAmp (cos + e)`, `hankelAmp ≤ C_d e^{-2πx}`, `|e| ≤ C/c'`: `E3Clause1`), and the compact range
  `[0, x_split]` by continuity (`UpperE5Decay.e5_clauses`);
* the decay `|h_0(x)| ≤ A e^{-c'L(x) - 2πx}` for `x ≥ x_split` (`E5Tail`) is the upper half of the two-sided asymptotics of
  `h_0 e^{c'L}` of Lemma C12 (1) (`E6`: `h_0 e^{c'L} = combAmp (1 + ε_tip)[cosh 2πη_II - cos(2π M_c + π/2) + E]` with
  `combAmp ≲ e^{-2πx}`); it is not derived from `E1`–`E4` here.  `E9Real` only gives the comb on `x ≤ ξ_* - r_*`.
-/

@[expose] public section

open Real Filter Topology Set Complex MeasureTheory

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open FormalResearch.ModularBootstrap.Upper.Membership FormalResearch.ModularBootstrap.FiveTerm.UpperE5
  FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.ModularBootstrap.FiveTerm

/-! ### 1. General-weight `E5` and `A3` over `D : UpperDatum` (`cts:upper-design` (3), `ctu:upper-transfer`) -/

/-- **`E5TailOf D`**: the real-axis tail of `h_0^{(D)}`, `|u^{(D)}(x)| ≤ A e^{-c L(x) - 2π x}` for
`x ≥ x_split^{(D)}` (open input from `E6` at general weight). -/
def E5TailOf (D : OuterStrip.UpperDatum) : Prop := UniformEst fun _ _ P c d =>
  ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x →
    |OuterStrip.uProfOf D P c d x| ≤ A * Real.exp (-(c * Lfun x) - 2 * π * x)

/-- **`E5HatTailOf D`**: the Hankel tail of `ĥ_0^{(D)} = 𝓗_w h_0^{(D)}`,
`|ĥ_0^{(D)}(c x²/3)| ≤ B e^{-c L(x) - 2π x}` for `x ≥ x_split^{(D)}` (supplied by `E3` at general weight). -/
def E5HatTailOf (D : OuterStrip.UpperDatum) : Prop := UniformEst fun _ _ P c d =>
  ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x →
    |OuterStrip.hhatProfOf D P c d x| ≤ B * Real.exp (-(c * Lfun x) - 2 * π * x)

/-- The physical pair widths of `E1Of D`, as a shell statement. -/
lemma e1Of_widths (D : OuterStrip.UpperDatum) (h1 : UpperE1.E1Of D) :
    UniformEst fun _ _ P c _ => ∀ k : ℕ, 2 ≤ k → |OuterStrip.epsPrimeOf D P c k| ≤ 1 / 8 := by
  refine UniformEst.imp h1 ⟨1, fun _ _ P c _ _ hS => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, hk, -⟩ := hS
  intro k hk2
  obtain ⟨-, -, h0, h8, -⟩ := hk k hk2
  exact abs_le.mpr ⟨by linarith, h8⟩

/-- **`E5` over any `D : UpperDatum`** (`cts:upper-design` (3), `ctu:upper-transfer`): decay, continuity,
and strip continuation of `h_0^{(D)}` and `ĥ_0^{(D)} = 𝓗_w h_0^{(D)}`, from `E1Of D` and the real/Hankel tails. -/
theorem e5Of (D : OuterStrip.UpperDatum) (h1 : UpperE1.E1Of D)
    (ht : E5TailOf D) (hh : E5HatTailOf D) : OuterStrip.E5Of D := by
  have hAll := ((e1Of_widths D h1).and ht (fun _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ h => h)).and hh (fun _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ h => h)
  refine hAll.imp' fun P => ?_
  obtain ⟨c4, hc4⟩ := eventually_atTop.mp ((UpperE3.tendsto_K_log_div (K := P.Kδ)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
  refine ⟨max c4 2, fun _ _ c d hc hS => ?_⟩
  obtain ⟨⟨hw, A, _, hu⟩, B, _, hhat⟩ := hS
  have hc2 : 2 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hδK : delta P.toCutoffParams c = P.Kδ * Real.log c / c := by
    unfold delta; rw [Real.rpow_neg_one]; field_simp
  have hlog : 0 < Real.log c := Real.log_pos (by linarith)
  have hδ0 : 0 < delta P.toCutoffParams c := by
    rw [hδK]; exact div_pos (mul_pos P.Kδ_pos hlog) hc0
  have hδ1 : delta P.toCutoffParams c < 1 / 10 := by
    rw [hδK]; exact hc4 c ((le_max_left _ _).trans hc)
  have hS0 := h0Of_stripContinuation D P hc0 d hδ0 hδ1 hw
  obtain ⟨Cc, hC0, hbd, hcont, hcont', hd, hd'⟩ :=
    e5_clausesOf D (P := P) (X := UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c)
      hc0 (envProfileOf_continuousOn D P d hS0) hu hhat
  exact ⟨Cc, hC0, hbd, hcont, hcont', hd, hd', OuterStrip.h0Of D P c d, hS0⟩

/-- **General-weight A3 from tails**: `TestClass (srcOf D) (c/12) (upperTest ...)` over any `D : UpperDatum`. -/
theorem membershipOf_of_tails (D : OuterStrip.UpperDatum) (h1 : UpperE1.E1Of D)
    (ht : E5TailOf D) (hh : E5HatTailOf D) :
    UniformEst fun _ _ P c d =>
      TestClass (OuterStrip.srcOf D) (c / 12)
        (upperTest (OuterStrip.srcOf D) (OuterStrip.h0Of D P c d) c) :=
  a3_membershipOf D (e5Of D h1 ht hh)

/-- **`E5HatTailOf D` from `E3Of D`** (`cts:SDV-upper`, `cts:upper-design` (3), `ctu:upper-transfer`):
the Region-II Hankel decay `|ĥ_0^{(D)}(c x²/3)| ≤ B e^{-c L(x) - 2π x}` for `x ≥ x_split^{(D)}`
follows directly from `E3Of D` alone (using `hankelAmpOf_le` at `F = 0` and `xsplitOf_ge_explicit`). -/
theorem e5HatTailOf_of_e3Of (D : OuterStrip.UpperDatum) (h3 : UpperE3.E3Of D) : E5HatTailOf D := by
  obtain ⟨r0, hr0, hE⟩ := h3
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hRν, hRP⟩ := hE rs hrs hsr
  refine ⟨⟨min (kTip / 10) R.ν0max, R.Kmin, R.CIlin, R.n0min⟩, lt_min (by positivity) hRν, fun P0 hP0 => ?_⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_left _ _)
  have hP0' : R.ok0 P0 := ⟨hP0.1.trans (min_le_right _ _), hP0.2⟩
  obtain ⟨C, hC, hP⟩ := hRP P0 hP0'
  have hgap : 0 < UpperE3.xsplitGap P0.ν0 := UpperE3.xsplitGap_pos P0.ν0_pos
  obtain ⟨c3, _, hc3⟩ := UpperE3.xsplitOf_ge_explicit D.toOuterTipDatum P0 hν
  obtain ⟨k₀, Kd, _, _, hdec⟩ := UpperE3.hankelAmpOf_le D (UpperE3.xsplitGap P0.ν0) 0 hgap
  obtain ⟨c4, hc4⟩ := eventually_atTop.mp ((UpperE3.tendsto_K_log_div (K := P0.Kδ)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40)))
  have hNg : 0 < Upper.Comb.cumulN (xiStar + UpperE3.xsplitGap P0.ν0) := by
    rw [← Upper.Comb.cumulN_xiStar]
    exact Upper.Comb.cumulN_strictMonoOn (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr (by linarith)) (by linarith)
  refine ⟨1, le_rfl, fun P hPP hok Dom hDom => ?_⟩
  subst hPP
  obtain ⟨c0, hc0⟩ := hP P rfl ⟨hP0', hok.2.1, hok.2.2⟩ Dom hDom
  refine ⟨max (max (max c0 c3) c4) 2, fun c hc d hd => ?_⟩
  have hc_c0 : c0 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hc_c3 : c3 ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hc_c4 : c4 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc2 : 2 ≤ c := (le_max_right _ _).trans hc
  have hc1 : 1 ≤ c := by linarith
  have hcpos : 0 < c := by linarith
  have hδK : delta P.toCutoffParams c = P.Kδ * Real.log c / c := by
    unfold delta; rw [Real.rpow_neg_one]; field_simp
  have hδ0 : 0 < delta P.toCutoffParams c := by
    rw [hδK]; exact div_pos (mul_pos P.Kδ_pos (Real.log_pos (by linarith))) hcpos
  have hδ40 : delta P.toCutoffParams c < 1 / 40 := by rw [hδK]; exact hc4 c hc_c4
  obtain ⟨⟨θ, e, he⟩, -, -⟩ := hc0 c hc_c0 d hd
  set M : ℝ := (Upper.Comb.cumulN (xiStar + UpperE3.xsplitGap P.ν0))⁻¹ + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨Kd * (delta P.toCutoffParams c) ^ (-(1 / 2 : ℝ)) * (1 + C * M), by positivity, fun x hx => ?_⟩
  have hrx : xiStar + UpperE3.xsplitGap P.ν0 ≤ x := (hc3 c hc_c3).trans hx
  have hxs : xiStar < x := by linarith
  obtain ⟨-, he_bd, hrep⟩ := he x hx
  have hNge : Upper.Comb.cumulN (xiStar + UpperE3.xsplitGap P.ν0) ≤ Upper.Comb.cumulN x :=
    Upper.Comb.cumulN_strictMonoOn.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr hxs.le) hrx
  have heM : |e x| ≤ C * M := by
    refine he_bd.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have h1 : (c * Upper.Comb.cumulN x)⁻¹ ≤ (Upper.Comb.cumulN (xiStar + UpperE3.xsplitGap P.ν0))⁻¹ := by
      rw [inv_le_inv₀ (mul_pos hcpos (lt_of_lt_of_le hNg hNge)) hNg]
      calc Upper.Comb.cumulN (xiStar + UpperE3.xsplitGap P.ν0)
          = 1 * Upper.Comb.cumulN (xiStar + UpperE3.xsplitGap P.ν0) := (one_mul _).symm
        _ ≤ c * Upper.Comb.cumulN x := mul_le_mul hc1 hNge hNg.le hcpos.le
    have h2 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
    linarith
  have hamp0 : 0 ≤ OuterStrip.hankelAmpOf D (delta P.toCutoffParams c) x := by
    rw [UpperE3.hankelAmpOf_eq D hxs]
    have := UpperE3.edgeF'_edgeV_pos hxs
    have : 0 < x := lt_trans xiStar_pos hxs
    positivity
  have hamp_bd : OuterStrip.hankelAmpOf D (delta P.toCutoffParams c) x ≤
      Kd * (delta P.toCutoffParams c) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * π * x)) :=
    hdec (F := fun _ => 0) (k := k₀) hδ0 hδ40 hrx le_rfl (fun _ _ => by simp) (by simp)
  have hcos := Real.abs_cos_le_one (2 * π * UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c x +
    π / 2 + DphiPh (delta P.toCutoffParams c) x + θ x)
  have hfac : |Real.cos (2 * π * UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c x +
      π / 2 + DphiPh (delta P.toCutoffParams c) x + θ x) + e x| ≤ 1 + C * M :=
    (abs_add_le _ _).trans (add_le_add hcos heM)
  have hexp : OuterStrip.hhatProfOf D P c d x =
      (OuterStrip.hankelAmpOf D (delta P.toCutoffParams c) x *
        (Real.cos (2 * π * UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c x +
          π / 2 + DphiPh (delta P.toCutoffParams c) x + θ x) + e x)) * Real.exp (-(c * Lfun x)) := by
    rw [← hrep, mul_assoc, ← Real.exp_add]; simp
  have hE : Real.exp (-(c * Lfun x) - 2 * π * x) = Real.exp (-(c * Lfun x)) * Real.exp (-(2 * π * x)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp, abs_mul, abs_mul, abs_of_nonneg hamp0, abs_of_nonneg (Real.exp_pos _).le, hE]
  have hCM0 : 0 ≤ 1 + C * M := (abs_nonneg _).trans hfac
  calc OuterStrip.hankelAmpOf D (delta P.toCutoffParams c) x *
        |Real.cos (2 * π * UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c x +
          π / 2 + DphiPh (delta P.toCutoffParams c) x + θ x) + e x| * Real.exp (-(c * Lfun x))
      ≤ (Kd * (delta P.toCutoffParams c) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * π * x))) *
          (1 + C * M) * Real.exp (-(c * Lfun x)) := by gcongr
    _ = (Kd * (delta P.toCutoffParams c) ^ (-(1 / 2 : ℝ)) * (1 + C * M)) *
          (Real.exp (-(c * Lfun x)) * Real.exp (-(2 * π * x))) := by ring

/-- **`E5` over any `D : UpperDatum` from `E5TailOf D` alone** (with `E1Of D` and `E3Of D` supplied
unconditionally by `e1Of D` and `e3Of D`). -/
theorem e5Of_of_tail (D : OuterStrip.UpperDatum) (ht : E5TailOf D) : OuterStrip.E5Of D :=
  e5Of D (UpperE1.e1Of D) ht (e5HatTailOf_of_e3Of D (UpperE3.e3Of D))

/-- **General-weight A3 from `E5TailOf D` alone**: `TestClass (srcOf D) (c/12) (upperTest ...)`
over any `D : UpperDatum`, needing only the real-axis Region-II tail (`E6`). -/
theorem membershipOf_of_tail (D : OuterStrip.UpperDatum) (ht : E5TailOf D) :
    UniformEst fun _ _ P c d =>
      TestClass (OuterStrip.srcOf D) (c / 12)
        (upperTest (OuterStrip.srcOf D) (OuterStrip.h0Of D P c d) c) :=
  a3_membershipOf D (e5Of_of_tail D ht)

/-- Virasoro bridge: `E5Of virasoroUpperDatum` implies Virasoro `E5`. -/
theorem e5_of_virasoro (h : OuterStrip.E5Of OuterStrip.virasoroUpperDatum) : E5 := by
  obtain ⟨r0, hr0, hE⟩ := h
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hRν, hRP⟩ := hE rs hrs hsr
  refine ⟨⟨min (kTip / 10) R.ν0max, R.Kmin, R.CIlin, R.n0min⟩, lt_min (by positivity) hRν, fun P0 hP0 => ?_⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_left _ _)
  have hP0' : R.ok0 P0 := ⟨hP0.1.trans (min_le_right _ _), hP0.2⟩
  obtain ⟨C, hC, hP⟩ := hRP P0 hP0'
  obtain ⟨c1m, _, hm⟩ := UpperE1.mid_point P0 hν
  refine ⟨C, hC, fun P hPP hok Db hDb => ?_⟩
  subst hPP
  obtain ⟨c0, hc0⟩ := hP P rfl ⟨hP0', hok.2.1, hok.2.2⟩ Db hDb
  refine ⟨max (max c0 c1m) 1, fun c hc d hd => ?_⟩
  have hc_c0 : c0 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_cm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcpos : 0 < c := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hc)
  have hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := fun j =>
    (UpperE1.chiSh_spec_half P.toCutoffParams hcpos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).1.le
  have hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) := fun k hk2 hkN =>
    (hm c hc_cm k hk2 hkN).1.le
  have hh0 := OuterStrip.h0Of_virasoro P c d hsh hct
  have hu := OuterStrip.uProfOf_virasoro P c d hsh hct
  have hhat := OuterStrip.hhatProfOf_virasoro P c d hsh hct
  have hres := hc0 c hc_c0 d hd
  dsimp only at hres ⊢
  rw [hh0, hu, hhat] at hres
  exact hres

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.e5Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e5Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.membershipOf_of_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms membershipOf_of_tails

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.e5HatTailOf_of_e3Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e5HatTailOf_of_e3Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.e5Of_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e5Of_of_tail

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.membershipOf_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms membershipOf_of_tail

/-! ### 2. Virasoro `E5` and `membership_of_tail` (exact original signatures preserved) -/

/-- **`E5Tail`: the real-axis tail of `h_0`**, `|h_0(x)| ≤ A(c', d, P) e^{-c'L(x) - 2πx}` for `x ≥ x_split` (the constant may depend on
`c'`, as in `E5`).  Open input of `e5` (a consequence of the two-sided asymptotics `E6`). -/
def E5Tail : Prop := UniformEst fun _ _ P c d =>
  ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, xsplit P.toCutoffParams c ≤ x →
    |uProf P c d x| ≤ A * Real.exp (-(c * Lfun x) - 2 * π * x)

/-- The widths of `E1`, as a shell statement. -/
lemma e1_widths (h1 : E1) : UniformEst fun _ _ P c _ => ∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8 := by
  refine UniformEst.imp h1 ⟨1, fun rs C P c d _ hS => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, hk, -⟩ := hS
  intro k hk2
  obtain ⟨-, -, h0, h8, -⟩ := hk k hk2
  exact abs_le.mpr ⟨by linarith, h8⟩

/-- **`E5`** (Lemma C11 (3)): decay, continuity and strip continuation of `h_0`, `ĥ_0`, from `E1`, `E2` and the tail `E5Tail`. -/
theorem e5 (h1 : E1) (h2 : E2) (ht : E5Tail) : E5 := by
  have hAll := ((e1_widths h1).and (UpperE3.e3_clause1 h1 h2) (fun _ _ _ _ _ _ _ _ _ h => h)
    (fun _ C C' P c d hc hC hCC' h => UpperE3.E3Clause1.mono hc hC hCC' h)).and ht
    (fun _ C C' P c d hc hC hCC' h => ⟨h.1, UpperE3.E3Clause1.mono hc hC hCC' h.2⟩) (fun _ _ _ _ _ _ _ _ _ h => h)
  refine hAll.imp' fun P => ?_
  obtain ⟨c4, hc4⟩ := eventually_atTop.mp ((UpperE3.tendsto_K_log_div (K := P.Kδ)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
  refine ⟨max c4 2, fun rs C c d hc hS => ?_⟩
  obtain ⟨⟨hw, hcl⟩, A, hA0, hu⟩ := hS
  obtain ⟨⟨θ, e, he⟩, ⟨Cd, hCd0, hCd⟩, hsplit⟩ := hcl
  have hc2 : 2 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hδK : delta P.toCutoffParams c = P.Kδ * Real.log c / c := by
    unfold delta; rw [Real.rpow_neg_one]; field_simp
  have hlog : 0 < Real.log c := Real.log_pos (by linarith)
  have hδ0 : 0 < delta P.toCutoffParams c := by
    rw [hδK]; exact div_pos (mul_pos P.Kδ_pos hlog) hc0
  have hδ1 : delta P.toCutoffParams c < 1 / 10 := by
    rw [hδK]; exact hc4 c ((le_max_left _ _).trans hc)
  have hS0 := h0Vir_stripContinuation P hc0 d hδ0 hδ1 hw
  have hX : 0 ≤ xsplit P.toCutoffParams c := (xiStar_pos.trans hsplit).le
  -- decay of `ĥ_0` for `x ≥ x_split`
  have hh : ∀ x : ℝ, xsplit P.toCutoffParams c ≤ x →
      |hhatProf P c d x| ≤ (Cd * (1 + (C : ℝ) * c⁻¹)) * Real.exp (-(c * Lfun x) - 2 * π * x) := by
    intro x hx
    obtain ⟨-, -, hrep, hec⟩ := he x hx
    obtain ⟨hamp0, hampd⟩ := hCd x hx
    have hcos := Real.abs_cos_le_one (2 * π * Mc P.toCutoffParams c x + π / 2 +
      DphiPh (delta P.toCutoffParams c) x + θ x)
    have hexp : hhatProf P c d x = (hankelAmp (delta P.toCutoffParams c) x *
        (Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2 + DphiPh (delta P.toCutoffParams c) x + θ x) + e x)) *
        Real.exp (-(c * Lfun x)) := by
      rw [← hrep, mul_assoc, ← Real.exp_add]; simp
    have hfac : |Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2 + DphiPh (delta P.toCutoffParams c) x + θ x) +
        e x| ≤ 1 + C * c⁻¹ := (abs_add_le _ _).trans (add_le_add hcos hec)
    rw [hexp, abs_mul, abs_mul, abs_of_nonneg hamp0, abs_of_nonneg (Real.exp_pos _).le]
    have hE : Real.exp (-(c * Lfun x) - 2 * π * x) = Real.exp (-(c * Lfun x)) * Real.exp (-(2 * π * x)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hE]
    have hb : 0 ≤ 1 + C * c⁻¹ := (abs_nonneg _).trans hfac
    calc hankelAmp (delta P.toCutoffParams c) x * |Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2 +
          DphiPh (delta P.toCutoffParams c) x + θ x) + e x| * Real.exp (-(c * Lfun x))
        ≤ (Cd * Real.exp (-(2 * π * x))) * (1 + C * c⁻¹) * Real.exp (-(c * Lfun x)) := by
          gcongr
      _ = (Cd * (1 + C * c⁻¹)) * (Real.exp (-(c * Lfun x)) * Real.exp (-(2 * π * x))) := by ring
  obtain ⟨Cc, hC0, hbd, hcont, hcont', hd, hd'⟩ := e5_clauses (P := P) (X := xsplit P.toCutoffParams c)
    hc0 (envProfile_continuousOn P d hS0) hu hh
  exact ⟨Cc, hC0, hbd, hcont, hcont', hd, hd', h0Vir P c d, hS0⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.e5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e5

/-- **A3 from the tail**: `c11_membership` (`g ∈ Ā`) for the comb of every parameter set of the shell, from `E1`, `E2`, `E5Tail`
(`a3_membership` applied to `e5`). -/
theorem membership_of_tail (h1 : E1) (h2 : E2) (ht : E5Tail) :
    UniformEst fun _ _ P c d => TestClass srcVir (c / 12) (upperTest srcVir (h0Vir P c d) c) :=
  a3_membership (e5 h1 h2 ht)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.membership_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms membership_of_tail

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
