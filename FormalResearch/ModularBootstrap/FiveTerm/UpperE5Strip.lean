module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Real
public import FormalResearch.ModularBootstrap.FiveTerm.UpperMainInputs
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Ext
public import FormalResearch.ModularBootstrap.Upper.Membership.Vacuum

/-!
# FIVE-U package E5, strip continuation of `h_0 = ℰ_δ B_D` (Lemma C11 (3), `cts:upper-design`)

`h_0 = ℰ_δ B_D` is holomorphic on `|Im b| < 1/2` and continuous on `|Im b| ≤ 1/2`: `ℰ_δ = EeExt δ` is holomorphic on
`|Im b| < 1/2 + η_δ` (`differentiableOn_EeExt`, `0 < δ < 1/10`) and `B_D` on `|Im b| < 7/8` (`bd_strip`, from the
physical-width bound `|ε'_k| ≤ 1/8` of `E1`).  `h_0` is even and real on `ℝ`.  Hence `H0 = h_0` is a
`StripContinuation c' (envProfile c' h_0)` (`h0Vir_stripContinuation`).  Class: proved.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

local notation "xO" => FormalResearch.ModularBootstrap.Upper.Membership.xOf

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE5

open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Design
  FormalResearch.ModularBootstrap.Upper.Positivity FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.Upper.Membership

/-- `B_D` is real on the real axis. -/
lemma bd_real (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8) (x : ℝ) :
    (BD P c d (x : ℂ)).im = 0 := by
  obtain ⟨r, -, hr, -⟩ := UpperE6.pairProd_real
    (fun j => chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (fun j => epsPrime P c (j + 2))
    (fun _ => UpperE6.chiTilde_nn ..) (fun j => hw (j + 2) (by omega))
    (by simpa only [neg_mul] using summable_exp_neg_pi_chiTilde P.toCutoffParams hc) x
  have h : BD P c d (x : ℂ) =
      (((Real.tanh (π * (x - chi1 P.toCutoffParams c d) / 2) *
        Real.tanh (π * (x + chi1 P.toCutoffParams c d) / 2)) * r : ℝ) : ℂ) := by
    unfold BD
    rw [blaschkeT_ofReal_eq]
    rw [hr]; push_cast; ring
  rw [h]; exact Complex.ofReal_im _

/-- `h_0` is even. -/
lemma h0Vir_neg (P : UpperParams) (c d : ℝ) {δ : ℝ} (hδ : δ = delta P.toCutoffParams c) (hδ0 : 0 < δ)
    (hδ4 : δ < 1 / 4) (b : ℂ) : h0Vir P c d (-b) = h0Vir P c d b := by
  unfold h0Vir
  rw [bd_neg, ← hδ, EeExt_neg hδ0 hδ4]

/-- `h_0` is real on `ℝ`. -/
lemma h0Vir_real (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (hδ0 : 0 < delta P.toCutoffParams c)
    (hδ4 : delta P.toCutoffParams c < 1 / 4)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8) (x : ℝ) :
    (h0Vir P c d (x : ℂ)).im = 0 := by
  unfold h0Vir
  rw [Complex.mul_im, bd_real P hc d hw x, (EeExt_real_pos hδ0 hδ4 x).2]
  ring

/-- **Strip continuation of `h_0`** (`StripContinuation`): `h_0` is continuous on `|Im b| ≤ 1/2`, holomorphic on
`|Im b| < 1/2`, and equals `h(c' b²/3)` on `ℝ`, where `h = envProfile c' h_0`. -/
theorem h0Vir_stripContinuation (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c < 1 / 10)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8) :
    StripContinuation c (envProfile c (h0Vir P c d)) (h0Vir P c d) := by
  have hδ4 : delta P.toCutoffParams c < 1 / 4 := by linarith
  have heta := (etaDelta_mem hδ0 hδ4).1
  have hE := differentiableOn_EeExt hδ0 hδ1
  have hB := (bd_strip (d := d) hc hw).1
  have hdiff : ∀ S : Set ℂ, (∀ b ∈ S, |b.im| < 1 / 2 + etaDelta (delta P.toCutoffParams c) ∧ |b.im| < 7 / 8) →
      DifferentiableOn ℂ (h0Vir P c d) S := fun S hS =>
    (hE.mono fun b hb => (hS b hb).1).mul (hB.mono fun b hb => (hS b hb).2)
  have hab : ∀ b : ℝ, h0Vir P c d (b : ℂ) = ((envProfile c (h0Vir P c d) (c * b ^ 2 / 3) : ℝ) : ℂ) := by
    intro b
    have hx : xO c (c * b ^ 2 / 3) = |b| := by
      rw [← sq_abs b]; exact xOf_comp hc (abs_nonneg b)
    have hev : h0Vir P c d ((|b| : ℝ) : ℂ) = h0Vir P c d (b : ℂ) := by
      rcases abs_choice b with h | h
      · rw [h]
      · rw [h, Complex.ofReal_neg, h0Vir_neg P c d rfl hδ0 hδ4]
    unfold envProfile
    rw [hx, hev]
    exact Complex.ext (by simp) (by simp [h0Vir_real P hc d hδ0 hδ4 hw b])
  exact ⟨(hdiff _ fun b hb => ⟨by have : |b.im| ≤ 1 / 2 := hb; linarith,
      by have : |b.im| ≤ 1 / 2 := hb; linarith⟩).continuousOn,
    hdiff _ fun b hb => ⟨by have : |b.im| < 1 / 2 := hb; linarith,
      by have : |b.im| < 1 / 2 := hb; linarith⟩, hab⟩

/-- The profile `h = envProfile c' h_0` is continuous on `[0, ∞)`. -/
theorem envProfile_continuousOn (P : UpperParams) {c : ℝ} (d : ℝ)
    (hS : StripContinuation c (envProfile c (h0Vir P c d)) (h0Vir P c d)) :
    ContinuousOn (envProfile c (h0Vir P c d)) (Ici 0) := by
  unfold envProfile
  refine Complex.continuous_re.comp_continuousOn (hS.cont.comp
    (Complex.continuous_ofReal.comp (continuousOn_xOf c)).continuousOn (fun t _ => ?_))
  show |((xO c t : ℝ) : ℂ).im| ≤ 1 / 2
  simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE5.h0Vir_stripContinuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h0Vir_stripContinuation

end FormalResearch.ModularBootstrap.FiveTerm.UpperE5
