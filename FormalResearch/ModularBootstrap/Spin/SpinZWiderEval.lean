module

public import FormalResearch.ModularBootstrap.Spin.SpinZWiderHelpers
public import FormalResearch.ModularBootstrap.Spin.SpinZHMajHolo
public import FormalResearch.ModularBootstrap.Spin.SpinD2SDQuad

/-!
# SPIN-Z: the bistrip continuation of the certified class `B` on the wider cone

`spinEvalWider` (Fourier continuation `spinGC` of a lifted test to `t_L, t_R >= -eta a`,
`0 <= eta < 1/2`) agrees with the pointwise value on every lifted certified test:
`spinEvalWider a (spinLiftTToR Psi) p = Psi p` for `Psi in SpinCertifiedT a`, `p in spinConeB (eta a)`.
This is the inclusion `B subseteq Abar` with its continuation, the ingredient that lets the
`Abar` threshold on `Omega_{-eta}^Z` be compared with the certified one (`SpinZWider`).

Both generators of `B` are treated: the odd Laguerre products (entire in `(t_L, t_R)`) and the radial
dual majorants `hMaj a beta0 (t_L + t_R)` (holomorphic for `Re > -2a`, `hMaj_exists_holo`; on the strip
`|Im b| < 1/2` one has `Re 2a(b_L^2 + b_R^2) > -a`).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.LP
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Spin

/-- `Psi` has a separately holomorphic bistrip continuation `PsiC (2a b_L^2) (2a b_R^2)`, equal to
`Psi` on the wider quadrant `t_L, t_R >= -eta a`. -/
def BistripCont (a η : ℝ) (Ψ : ℝ × ℝ → ℝ) : Prop :=
  ∃ ΨC : ℂ → ℂ → ℂ,
    (∀ bR ∈ spinStrip (1 / 2), DifferentiableOn ℂ
      (fun bL => ΨC (2 * (a : ℂ) * bL ^ 2) (2 * (a : ℂ) * bR ^ 2)) (spinStrip (1 / 2))) ∧
    (∀ bL ∈ spinStrip (1 / 2), DifferentiableOn ℂ
      (fun bR => ΨC (2 * (a : ℂ) * bL ^ 2) (2 * (a : ℂ) * bR ^ 2)) (spinStrip (1 / 2))) ∧
    (∀ tL tR : ℝ, -(η * a) ≤ tL → -(η * a) ≤ tR → ΨC (tL : ℂ) (tR : ℂ) = ((Ψ (tL, tR) : ℝ) : ℂ))

lemma re_two_a_sq_add {a : ℝ} (ha : 0 < a) {bL bR : ℂ} (hL : bL ∈ spinStrip (1 / 2))
    (hR : bR ∈ spinStrip (1 / 2)) :
    -(2 * a) < (2 * (a : ℂ) * bL ^ 2 + 2 * (a : ℂ) * bR ^ 2).re := by
  have h1 : |bL.im| < 1 / 2 := hL
  have h2 : |bR.im| < 1 / 2 := hR
  have h1' : bL.im ^ 2 < 1 / 4 := by nlinarith [abs_lt.1 h1]
  have h2' : bR.im ^ 2 < 1 / 4 := by nlinarith [abs_lt.1 h2]
  have : (2 * (a : ℂ) * bL ^ 2 + 2 * (a : ℂ) * bR ^ 2).re =
      2 * a * (bL.re ^ 2 - bL.im ^ 2) + 2 * a * (bR.re ^ 2 - bR.im ^ 2) := by
    simp [pow_two]
  rw [this]
  nlinarith [sq_nonneg bL.re, sq_nonneg bR.re, mul_pos ha ha]

lemma BistripCont.zero (a η : ℝ) : BistripCont a η 0 :=
  ⟨fun _ _ => 0, fun _ _ => differentiableOn_const 0, fun _ _ => differentiableOn_const 0,
    fun _ _ _ _ => by simp⟩

lemma BistripCont.add {a η : ℝ} {f g : ℝ × ℝ → ℝ} (hf : BistripCont a η f)
    (hg : BistripCont a η g) : BistripCont a η (f + g) := by
  obtain ⟨F, hFL, hFR, hFe⟩ := hf
  obtain ⟨G, hGL, hGR, hGe⟩ := hg
  refine ⟨fun z₁ z₂ => F z₁ z₂ + G z₁ z₂, fun bR hbR => (hFL bR hbR).add (hGL bR hbR),
    fun bL hbL => (hFR bL hbL).add (hGR bL hbL), fun tL tR h1 h2 => ?_⟩
  simp [hFe tL tR h1 h2, hGe tL tR h1 h2]

lemma BistripCont.smul {a η : ℝ} (r : ℝ) {f : ℝ × ℝ → ℝ} (hf : BistripCont a η f) :
    BistripCont a η (r • f) := by
  obtain ⟨F, hFL, hFR, hFe⟩ := hf
  refine ⟨fun z₁ z₂ => (r : ℂ) * F z₁ z₂, fun bR hbR => (hFL bR hbR).const_mul _,
    fun bL hbL => (hFR bL hbL).const_mul _, fun tL tR h1 h2 => ?_⟩
  simp [hFe tL tR h1 h2]

/-- Every certified test has a bistrip continuation on the wider quadrant. -/
theorem bistripCont_certified {a η : ℝ} (ha : 0 < a) (hη1 : η < 1 / 2)
    {Ψ : ℝ × ℝ → ℝ} (hΨ : SpinCertifiedT a Ψ) : BistripCont a η Ψ := by
  unfold SpinCertifiedT at hΨ
  refine Submodule.span_induction (p := fun Ψ₀ _ => BistripCont a η Ψ₀) ?_ ?_ ?_ ?_ hΨ
  · rintro _ (⟨m, n, -, rfl⟩ | ⟨β₀, -, -, rfl⟩)
    · have hA : ∀ k : ℕ, Differentiable ℂ
          (fun b : ℂ => lagPsiC (1 / 2) k (2 * (a : ℂ) * b ^ 2)) :=
        fun k => (lagPsiC_differentiable _ _).comp (by fun_prop)
      refine ⟨fun z₁ z₂ => (1 / 2 : ℂ) *
          (lagPsiC (1 / 2) m z₁ * lagPsiC (1 / 2) n z₂ +
            lagPsiC (1 / 2) m z₂ * lagPsiC (1 / 2) n z₁),
        fun bR _ => ?_, fun bL _ => ?_, fun tL tR _ _ => ?_⟩
      · refine Differentiable.differentiableOn ?_
        show Differentiable ℂ (fun bL : ℂ => (1 / 2 : ℂ) *
          (lagPsiC (1 / 2) m (2 * (a : ℂ) * bL ^ 2) * lagPsiC (1 / 2) n (2 * (a : ℂ) * bR ^ 2) +
            lagPsiC (1 / 2) m (2 * (a : ℂ) * bR ^ 2) * lagPsiC (1 / 2) n (2 * (a : ℂ) * bL ^ 2)))
        exact (((hA m).mul_const _).add ((hA n).const_mul _)).const_mul _
      · refine Differentiable.differentiableOn ?_
        show Differentiable ℂ (fun bR : ℂ => (1 / 2 : ℂ) *
          (lagPsiC (1 / 2) m (2 * (a : ℂ) * bL ^ 2) * lagPsiC (1 / 2) n (2 * (a : ℂ) * bR ^ 2) +
            lagPsiC (1 / 2) m (2 * (a : ℂ) * bR ^ 2) * lagPsiC (1 / 2) n (2 * (a : ℂ) * bL ^ 2)))
        exact (((hA n).const_mul _).add ((hA m).mul_const _)).const_mul _
      · simp only [lagPsiC_ofReal]
        unfold spinOddLagBasisT
        push_cast
        ring
    · obtain ⟨H, hH, hHe⟩ := hMaj_exists_holo β₀ ha
      have hmaps : ∀ bR ∈ spinStrip (1 / 2), ∀ bL ∈ spinStrip (1 / 2),
          (2 * (a : ℂ) * bL ^ 2 + 2 * (a : ℂ) * bR ^ 2) ∈ {z : ℂ | -(2 * a) < z.re} :=
        fun bR hbR bL hbL => re_two_a_sq_add ha hbL hbR
      refine ⟨fun z₁ z₂ => H (z₁ + z₂), fun bR hbR => ?_, fun bL hbL => ?_, fun tL tR h1 h2 => ?_⟩
      · exact DifferentiableOn.comp (f := fun bL : ℂ => 2 * (a : ℂ) * bL ^ 2 + 2 * (a : ℂ) * bR ^ 2) hH
          (Differentiable.differentiableOn (by fun_prop)) (fun bL hbL => hmaps bR hbR bL hbL)
      · exact DifferentiableOn.comp (f := fun bR : ℂ => 2 * (a : ℂ) * bL ^ 2 + 2 * (a : ℂ) * bR ^ 2) hH
          (Differentiable.differentiableOn (by fun_prop)) (fun bR hbR => hmaps bR hbR bL hbL)
      · have hlt : -(2 * a) < tL + tR := by nlinarith
        have := hHe (tL + tR) hlt
        simp only [Complex.ofReal_add] at this
        exact this
  · exact BistripCont.zero a η
  · intro f g _ _ hf hg
    exact hf.add hg
  · intro r f _ hf
    exact hf.smul r

/-- **`B subseteq Abar` with its continuation.**  For `Psi in SpinCertifiedT a` the bistrip
continuation of its lift is the pointwise value on `t_L, t_R >= -eta a`, `0 <= eta < 1/2`. -/
theorem spinEvalWider_lift_certified {a η : ℝ} (ha : 2 ≤ a) (hη0 : 0 ≤ η) (hη1 : η < 1 / 2)
    {Ψ : ℝ × ℝ → ℝ} (hΨ : SpinCertifiedT a Ψ) {p : ℝ × ℝ} (hp : p ∈ spinConeB (η * a)) :
    spinEvalWider a (spinLiftTToR Ψ) p = Ψ p := by
  have ha_pos : 0 < a := by linarith
  obtain ⟨ΨC, hΨL, hΨR, hΨeq⟩ := bistripCont_certified ha_pos hη1 hΨ
  have hc25 : 25 ≤ 12 * a + 1 := by linarith
  have hS24 := spinS24.1 hc25 (θ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨_, _, hagree⟩ := hS24
  have hΦ_test : SpinTestClass a (spinLiftTToR Ψ) :=
    (spinLiftTToR_mem_SpinTestClassJ ha hΨ).base
  have hΦ_alg : SpinTestClass (((12 * a + 1) - 1) / 12) (spinLiftTToR Ψ) := by
    simpa [show ((12 * a + 1) - 1) / 12 = a by ring] using hΦ_test
  have hhol := hagree hΦ_alg
  simp only [show ((12 * a + 1) - 1) / 12 = a by ring] at hhol
  have hnn : ∀ x : ℝ, -(η * a) ≤ 2 * a * x ^ 2 := fun x => by
    nlinarith [sq_nonneg x, mul_nonneg hη0 ha_pos.le]
  have hcomp_eq : ∀ bL ∈ spinStrip (1 / 2), ∀ bR ∈ spinStrip (1 / 2),
      spinGC a (spinLiftTToR Ψ) bL bR = ΨC (2 * (a : ℂ) * bL ^ 2) (2 * (a : ℂ) * bR ^ 2) := by
    refine spin_sep_holo_eq_on_strip hhol.2.2.1 hhol.2.2.2.1
      (fun bR hbR => hΨL bR hbR) (fun bL hbL => hΨR bL hbL) fun xL xR => ?_
    rw [hhol.2.2.2.2.1 xL xR]
    have hxL : 2 * (a : ℂ) * (xL : ℂ) ^ 2 = ((2 * a * xL ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hxR : 2 * (a : ℂ) * (xR : ℂ) ^ 2 = ((2 * a * xR ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hxL, hxR, hΨeq _ _ (hnn xL) (hnn xR)]
    unfold spinG spinLiftTToR
    congr 1
    have ht1 : (2 * Real.sqrt a * xL) ^ 2 / 2 = 2 * a * xL ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ha_pos.le]; ring
    have ht2 : (2 * Real.sqrt a * xR) ^ 2 / 2 = 2 * a * xR ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ha_pos.le]; ring
    rw [ht1, ht2]
  set bL : ℂ := Complex.sqrt (2 * (p.1 : ℂ)) / (2 * (Real.sqrt a : ℂ))
  set bR : ℂ := Complex.sqrt (2 * (p.2 : ℂ)) / (2 * (Real.sqrt a : ℂ))
  have hbL_mem : bL ∈ spinStrip (1 / 2) := wider_b_mem_spinStrip ha_pos hη0 hη1 hp.1
  have hbR_mem : bR ∈ spinStrip (1 / 2) := wider_b_mem_spinStrip ha_pos hη0 hη1 hp.2
  have hsqa_c : (Real.sqrt a : ℂ) ^ 2 = (a : ℂ) := by norm_cast; exact Real.sq_sqrt ha_pos.le
  have ha_ne_c : (a : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
  have h2a_bL : 2 * (a : ℂ) * bL ^ 2 = (p.1 : ℂ) := by
    dsimp [bL]
    have h2p1 : 2 * (p.1 : ℂ) = ((2 * p.1 : ℝ) : ℂ) := by push_cast; rfl
    rw [div_pow, h2p1, complex_sqrt_ofReal_sq, mul_pow, hsqa_c]
    push_cast
    field_simp [ha_ne_c]
  have h2a_bR : 2 * (a : ℂ) * bR ^ 2 = (p.2 : ℂ) := by
    dsimp [bR]
    have h2p2 : 2 * (p.2 : ℂ) = ((2 * p.2 : ℝ) : ℂ) := by push_cast; rfl
    rw [div_pow, h2p2, complex_sqrt_ofReal_sq, mul_pow, hsqa_c]
    push_cast
    field_simp [ha_ne_c]
  unfold spinEvalWider
  rw [hcomp_eq bL hbL_mem bR hbR_mem, h2a_bL, h2a_bR, hΨeq p.1 p.2 hp.1 hp.2, Complex.ofReal_re]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinEvalWider_lift_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinEvalWider_lift_certified

end FormalResearch.ModularBootstrap.Spin.SpinZ
