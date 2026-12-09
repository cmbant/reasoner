module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Setting.JacobiFamily
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkReg
public import FormalResearch.JacobiEigenvectors.TheoremA.GeometrySoftUnif

/-!
# Paper J, `bandHi_reg`: smoothness of the maximum of the frozen `f_+` in the freezing parameter (core, one `mu`)

Source: Paper J `app_thmA.tex`, `thm:smo-BSr`, "Soft windows": "`X_s^+(t)` is `C^p` in `t` (a nondegenerate maximum)".

For `C^{k+1}` symbols `a0, a1, b0, b1` on `[0, L]` and the frozen principal symbols `a0 + s a1`, `b0 + s b1`, suppose that for `|s| < t0`
(H1) and (H3) hold at `s` (`Hyp`).  Then `s -> X_s^+(s) = max_{[0,L]} f_+^{(s)}` is `C^k` on `(-t0, t0)` (`k >= 1`).

Proof (proved, no numerics): `f_+^{(s)}(u) = Phi(s, u) = b0 + s b1 + 2 sqrt(u (L-u) (a0 + s a1))` is `C^{k+1}` jointly near every
`(s, u)` with `0 < u < L`, `a0 + s a1 > 0` (square root of a positive `C^{k+1}` function); the maximiser `uc(s)` is unique (H3), hence
continuous in `s` (`SoftUnif.uc_continuousOn`), a zero of `partial_u Phi` with `partial_u^2 Phi < 0` (H3), so `uc` is `C^k` by the
implicit function theorem (`contDiffAt_implicit_of_eq`), and `X_s^+(s) = Phi(s, uc s)` is `C^k` by composition.  No envelope theorem is needed.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology FormalResearch.JacobiEigenvectors.Setting

/-- The frozen `f_+` as a function of `(s, u)`: `b0 u + s b1 u + 2 sqrt (u (L - u) (a0 u + s a1 u))`. -/
def phiFz (L : ℝ) (a0 a1 b0 b1 : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (b0 p.2 + p.1 * b1 p.2) + 2 * Real.sqrt (p.2 * (L - p.2) * (a0 p.2 + p.1 * a1 p.2))

lemma fPlus_frozen_eq (L : ℝ) (a0 a1 b0 b1 : ℝ → ℝ) (s : ℝ) :
    fPlus L (fun u => a0 u + s * a1 u) (fun u => b0 u + s * b1 u) = fun u => phiFz L a0 a1 b0 b1 (s, u) := rfl

section Single

variable {L : ℝ} {a0 a1 b0 b1 : ℝ → ℝ}

/-- `Phi` is `C^n` jointly at `(s, u)` with `0 < u < L` and positive frozen `G_0`. -/
lemma contDiffAt_phiFz {n : WithTop ℕ∞}
    (ha0 : ContDiffOn ℝ n a0 (Icc 0 L)) (ha1 : ContDiffOn ℝ n a1 (Icc 0 L))
    (hb0 : ContDiffOn ℝ n b0 (Icc 0 L)) (hb1 : ContDiffOn ℝ n b1 (Icc 0 L))
    {s u : ℝ} (hu0 : 0 < u) (huL : u < L) (hpos : 0 < a0 u + s * a1 u) :
    ContDiffAt ℝ n (phiFz L a0 a1 b0 b1) (s, u) := by
  have hI : Icc 0 L ∈ 𝓝 u := Icc_mem_nhds hu0 huL
  have A0 : ContDiffAt ℝ n (fun p : ℝ × ℝ => a0 p.2) (s, u) :=
    ContDiffAt.comp (s, u) (ha0.contDiffAt hI) contDiffAt_snd
  have A1 : ContDiffAt ℝ n (fun p : ℝ × ℝ => a1 p.2) (s, u) :=
    ContDiffAt.comp (s, u) (ha1.contDiffAt hI) contDiffAt_snd
  have B0 : ContDiffAt ℝ n (fun p : ℝ × ℝ => b0 p.2) (s, u) :=
    ContDiffAt.comp (s, u) (hb0.contDiffAt hI) contDiffAt_snd
  have B1 : ContDiffAt ℝ n (fun p : ℝ × ℝ => b1 p.2) (s, u) :=
    ContDiffAt.comp (s, u) (hb1.contDiffAt hI) contDiffAt_snd
  have hE : ContDiffAt ℝ n (fun p : ℝ × ℝ => p.2 * (L - p.2) * (a0 p.2 + p.1 * a1 p.2)) (s, u) :=
    (contDiffAt_snd.mul (contDiffAt_const.sub contDiffAt_snd)).mul (A0.add (contDiffAt_fst.mul A1))
  have hne : (fun p : ℝ × ℝ => p.2 * (L - p.2) * (a0 p.2 + p.1 * a1 p.2)) (s, u) ≠ 0 := by
    have : 0 < u * (L - u) * (a0 u + s * a1 u) := by
      have : 0 < L - u := by linarith
      positivity
    exact this.ne'
  exact (B0.add (contDiffAt_fst.mul B1)).add (contDiffAt_const.mul (hE.sqrt hne))

/-- The partial derivative in the second variable. -/
lemma hasDerivAt_partial {Φ : ℝ × ℝ → ℝ} {s u : ℝ} (h : DifferentiableAt ℝ Φ (s, u)) :
    HasDerivAt (fun w => Φ (s, w)) (fderiv ℝ Φ (s, u) (0, 1)) u := by
  have hfd := h.hasFDerivAt
  have h2 := (hfd.comp u ((hasDerivAt_const u s).prodMk (hasDerivAt_id u)).hasFDerivAt).hasDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul] using h2

/-- A function `fPlus` of continuous symbols is continuous on `[0, L]`, hence bounded by its supremum there. -/
lemma fPlus_le_Xsp {G B : ℝ → ℝ} (hG : ContinuousOn G (Icc 0 L)) (hB : ContinuousOn B (Icc 0 L))
    {v : ℝ} (hv : v ∈ Icc 0 L) : fPlus L G B v ≤ Xsp L G B := by
  have hc : ContinuousOn (fPlus L G B) (Icc 0 L) := by
    unfold fPlus E0
    exact hB.add (continuousOn_const.mul
      ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul hG).sqrt)
  have hbdd : BddAbove (fPlus L G B '' Icc 0 L) := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  exact le_csSup hbdd ⟨v, hv, rfl⟩

/-- **The maximum of the frozen `f_+` is `C^k` in the freezing parameter** (one `mu`; see the module docstring). -/
theorem contDiffAt_Xsp_param {k : ℕ} (hk : 1 ≤ k)
    (ha0 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) a0 (Icc 0 L)) (ha1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) a1 (Icc 0 L))
    (hb0 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) b0 (Icc 0 L)) (hb1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) b1 (Icc 0 L))
    {t0 g : ℝ}
    (hH : ∀ s : ℝ, |s| < t0 → Hyp L (fun u => a0 u + s * a1 u) (fun u => b0 u + s * b1 u) g) :
    ∀ t ∈ Ioo (-t0) t0, ContDiffAt ℝ (k : WithTop ℕ∞)
      (fun s => Xsp L (fun u => a0 u + s * a1 u) (fun u => b0 u + s * b1 u)) t := by
  intro t ht
  have hnk : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hnk1 : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have habs : ∀ s ∈ Ioo (-t0) t0, |s| < t0 := fun s hs => abs_lt.mpr ⟨hs.1, hs.2⟩
  have hex : ∀ s : ℝ, ∃ u : ℝ, |s| < t0 →
      0 < u ∧ u < L ∧
      (∀ v ∈ Icc 0 L, fPlus L (fun u => a0 u + s * a1 u) (fun u => b0 u + s * b1 u) v =
        Xsp L (fun u => a0 u + s * a1 u) (fun u => b0 u + s * b1 u) ↔ v = u) ∧
      deriv (deriv (fPlus L (fun u => a0 u + s * a1 u) (fun u => b0 u + s * b1 u))) u < 0 := by
    intro s
    by_cases hs : |s| < t0
    · obtain ⟨u, h1, h2, h3, h4⟩ := (hH s hs).H3p
      exact ⟨u, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose uc huc using hex
  have hcA0 : ContinuousOn a0 (Icc 0 L) := ha0.continuousOn
  have hcA1 : ContinuousOn a1 (Icc 0 L) := ha1.continuousOn
  have hcB0 : ContinuousOn b0 (Icc 0 L) := hb0.continuousOn
  have hcB1 : ContinuousOn b1 (Icc 0 L) := hb1.continuousOn
  have hsupp : ∀ s ∈ Ioo (-t0) t0, ∀ v ∈ Icc 0 L, phiFz L a0 a1 b0 b1 (s, v) ≤ phiFz L a0 a1 b0 b1 (s, uc s) := by
    intro s hs v hv
    obtain ⟨h1, h2, h3, -⟩ := huc s (habs s hs)
    have hle := fPlus_le_Xsp (L := L) (G := fun u => a0 u + s * a1 u) (B := fun u => b0 u + s * b1 u)
      (hcA0.add (continuousOn_const.mul hcA1)) (hcB0.add (continuousOn_const.mul hcB1)) hv
    have heq : phiFz L a0 a1 b0 b1 (s, uc s) =
        Xsp L (fun u => a0 u + s * a1 u) (fun u => b0 u + s * b1 u) := (h3 (uc s) ⟨h1.le, h2.le⟩).mpr rfl
    rw [heq]; exact hle
  -- continuity of `uc` on `(-t0, t0)`
  have hcont : ContinuousOn (fun p : ℝ × ℝ => phiFz L a0 a1 b0 b1 (p.1, p.2)) (Ioo (-t0) t0 ×ˢ Icc 0 L) := by
    have mp : ∀ p ∈ Ioo (-t0) t0 ×ˢ Icc 0 L, p.2 ∈ Icc 0 L := fun p hp => hp.2
    have e0 := hcA0.comp continuousOn_snd mp
    have e1 := hcA1.comp continuousOn_snd mp
    have f0 := hcB0.comp continuousOn_snd mp
    have f1 := hcB1.comp continuousOn_snd mp
    unfold phiFz
    exact (f0.add (continuousOn_fst.mul f1)).add (continuousOn_const.mul
      (Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_snd.mul (continuousOn_const.sub continuousOn_snd)).mul
          (e0.add (continuousOn_fst.mul e1)))))
  have huc_cont : ContinuousOn uc (Ioo (-t0) t0) := by
    refine FormalResearch.JacobiEigenvectors.TheoremA.SoftUnif.uc_continuousOn
      (f := fun s u => phiFz L a0 a1 b0 b1 (s, u)) hcont
      (fun s hs => ⟨(huc s (habs s hs)).1.le, (huc s (habs s hs)).2.1.le⟩)
      (fun s hs v hv => hsupp s hs v hv) ?_
    intro s hs v hv hle
    obtain ⟨h1, h2, h3, -⟩ := huc s (habs s hs)
    have hXe : Xsp L (fun u => a0 u + s * a1 u) (fun u => b0 u + s * b1 u) =
        phiFz L a0 a1 b0 b1 (s, uc s) := ((h3 (uc s) ⟨h1.le, h2.le⟩).mpr rfl).symm
    have hv' := (h3 v hv).mp (by
      have := hsupp s hs v hv
      show phiFz L a0 a1 b0 b1 (s, v) = Xsp L (fun u => a0 u + s * a1 u) (fun u => b0 u + s * b1 u)
      rw [hXe]; exact le_antisymm this hle)
    exact hv'
  -- Phi is C^{k+1} at the graph points
  have hgpos : ∀ s ∈ Ioo (-t0) t0, 0 < a0 (uc s) + s * a1 (uc s) := by
    intro s hs
    obtain ⟨h1, h2, -, -⟩ := huc s (habs s hs)
    have hh := hH s (habs s hs)
    have := hh.G0_lb (uc s) ⟨h1.le, h2.le⟩
    linarith [hh.gstar_pos]
  have hΦ : ∀ s ∈ Ioo (-t0) t0, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (phiFz L a0 a1 b0 b1) (s, uc s) :=
    fun s hs => contDiffAt_phiFz ha0 ha1 hb0 hb1 (huc s (habs s hs)).1 (huc s (habs s hs)).2.1 (hgpos s hs)
  have hΨ : ContDiffAt ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ => fderiv ℝ (phiFz L a0 a1 b0 b1) p (0, 1)) (t, uc t) :=
    ((hΦ t ht).fderiv_right (m := (k : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiffAt_const
  have hsol : ∀ᶠ s in 𝓝 t, fderiv ℝ (phiFz L a0 a1 b0 b1) (s, uc s) (0, 1) = 0 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hd : DifferentiableAt ℝ (phiFz L a0 a1 b0 b1) (s, uc s) := (hΦ s hs).differentiableAt hnk1
    have hD := hasDerivAt_partial hd
    obtain ⟨h1, h2, -, -⟩ := huc s (habs s hs)
    have hmax : IsLocalMax (fun w => phiFz L a0 a1 b0 b1 (s, w)) (uc s) :=
      Filter.mem_of_superset (Icc_mem_nhds h1 h2) (fun v hv => hsupp s hs v hv)
    exact hmax.hasDerivAt_eq_zero hD
  -- nondegeneracy
  obtain ⟨hu0, huL, -, hdd⟩ := huc t (habs t ht)
  have hLy : deriv (fun w => fderiv ℝ (phiFz L a0 a1 b0 b1) (t, w) (0, 1)) (uc t) ≠ 0 := by
    have hI : Icc 0 L ∈ 𝓝 (uc t) := Icc_mem_nhds hu0 huL
    have hc1 : ContinuousAt (fun w => a0 w + t * a1 w) (uc t) :=
      (ha0.contDiffAt hI).continuousAt.add (continuousAt_const.mul (ha1.contDiffAt hI).continuousAt)
    have hev : ∀ᶠ w in 𝓝 (uc t), 0 < w ∧ w < L ∧ 0 < a0 w + t * a1 w := by
      have e1 : ∀ᶠ w in 𝓝 (uc t), 0 < w := lt_mem_nhds hu0
      have e2 : ∀ᶠ w in 𝓝 (uc t), w < L := gt_mem_nhds huL
      have e3 : ∀ᶠ w in 𝓝 (uc t), 0 < a0 w + t * a1 w :=
        hc1.eventually (lt_mem_nhds (hgpos t ht))
      filter_upwards [e1, e2, e3] with w h1 h2 h3 using ⟨h1, h2, h3⟩
    have hEq : (fun w => fderiv ℝ (phiFz L a0 a1 b0 b1) (t, w) (0, 1)) =ᶠ[𝓝 (uc t)]
        deriv (fun w => phiFz L a0 a1 b0 b1 (t, w)) := by
      filter_upwards [hev] with w hw
      have hd : DifferentiableAt ℝ (phiFz L a0 a1 b0 b1) (t, w) :=
        (contDiffAt_phiFz ha0 ha1 hb0 hb1 hw.1 hw.2.1 hw.2.2).differentiableAt hnk1
      exact (hasDerivAt_partial hd).deriv.symm
    rw [hEq.deriv_eq]
    rw [← fPlus_frozen_eq L a0 a1 b0 b1 t]
    exact hdd.ne
  have hη : ContDiffAt ℝ (k : WithTop ℕ∞) uc t :=
    contDiffAt_implicit_of_eq (n := (k : WithTop ℕ∞)) hnk
      (L := fun p : ℝ × ℝ => fderiv ℝ (phiFz L a0 a1 b0 b1) p (0, 1)) (R := fun _ => (0 : ℝ))
      hΨ contDiffAt_const rfl (huc_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2)) hsol hLy
  -- the maximum value
  have hcomp : ContDiffAt ℝ (k : WithTop ℕ∞) (fun s => phiFz L a0 a1 b0 b1 (s, uc s)) t := by
    have hΦk : ContDiffAt ℝ (k : WithTop ℕ∞) (phiFz L a0 a1 b0 b1) (t, uc t) :=
      (hΦ t ht).of_le (by exact_mod_cast Nat.le_succ k)
    exact ContDiffAt.comp (f := fun s => (s, uc s)) t hΦk (contDiffAt_id.prodMk hη)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  obtain ⟨h1, h2, h3, -⟩ := huc s (habs s hs)
  exact ((h3 (uc s) ⟨h1.le, h2.le⟩).mpr rfl).symm

end Single

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.contDiffAt_Xsp_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.contDiffAt_Xsp_param

end FormalResearch.JacobiEigenvectors.Charts
