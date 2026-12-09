module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkC4Int
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulk

/-!
# Paper J, Phase III P2a: local-to-global jets and the raw symbol `q`

* `Jloc`, `jetFam_global_of_local`: a jet family on the whole interval `[0, T]` follows from
  jet families on the local windows `Jloc T u0 ε` around every `(p0, u0)`.
* `bulkQRaw_jets`: the symbol `q(u; μ, X) = (X - B_0(u)) / √((L - u) G_0(u))` is a jet family of the
  order of `PrincipalReg F K r` on `P × [0, c + σ]`.
* `Omod_contDiffOn`, `Ftilde_contDiffOn`, `Lfun_contDiffOn`, `PhiH_contDiffOn`: the model
  functions of `eq:tha-matchO`, `eq:tha-matchF`, `eq:smo-SWC.15` are `C^n` for every `n`
  (`lem:smo-budget` (b)).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA

section Local

/-- The window `[max 0 (u0 - ε), min T (u0 + ε)] = [0, T] ∩ [u0 - ε, u0 + ε]` around `u0`. -/
def Jloc (T u0 ε : ℝ) : Set ℝ := Icc (max 0 (u0 - ε)) (min T (u0 + ε))

lemma Jloc_eq (T u0 ε : ℝ) : Jloc T u0 ε = Icc 0 T ∩ Icc (u0 - ε) (u0 + ε) := by
  ext u; simp only [Jloc, mem_Icc, max_le_iff, le_min_iff, mem_inter_iff]; tauto

lemma mem_Jloc_self {T u0 ε : ℝ} (hu0 : u0 ∈ Icc 0 T) (hε : 0 < ε) : u0 ∈ Jloc T u0 ε := by
  rw [Jloc_eq]; exact ⟨hu0, by constructor <;> linarith⟩

lemma Jloc_subset (T u0 ε : ℝ) : Jloc T u0 ε ⊆ Icc 0 T := by
  rw [Jloc_eq]; exact inter_subset_left

lemma uniqueDiffOn_Jloc {T u0 ε : ℝ} (hT : 0 < T) (hu0 : u0 ∈ Icc 0 T) (hε : 0 < ε) :
    UniqueDiffOn ℝ (Jloc T u0 ε) := by
  refine uniqueDiffOn_Icc ?_
  rcases le_total 0 (u0 - ε) with h | h
  · rw [max_eq_right h]
    rcases le_total T (u0 + ε) with h' | h'
    · rw [min_eq_left h']; linarith [hu0.2]
    · rw [min_eq_right h']; linarith
  · rw [max_eq_left h]
    rcases le_total T (u0 + ε) with h' | h'
    · rw [min_eq_left h']; exact hT
    · rw [min_eq_right h']; linarith [hu0.1]

lemma Jloc_mem_nhdsWithin {T u0 ε : ℝ} (hε : 0 < ε) : Jloc T u0 ε ∈ 𝓝[Icc 0 T] u0 := by
  rw [Jloc_eq]
  exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)))

variable {Q : Type*} [TopologicalSpace Q]

/-- From local to global: a jet family on `[0, T]` is the same as jet families on the windows
`Jloc T u0 ε` around each `(p0, u0)`, for a neighbourhood `S` of `p0` in `P`. -/
theorem jetFam_global_of_local {P : Set Q} {T : ℝ} {k : ℕ} {φ : Q → ℝ → ℝ}
    (h : ∀ p0 ∈ P, ∀ u0 ∈ Icc 0 T, ∃ ε > 0, ∃ S ∈ 𝓝[P] p0, JetFam S (Jloc T u0 ε) k φ) :
    JetFam P (Icc 0 T) k φ := by
  refine ⟨fun p hp u0 hu0 => ?_, fun j hj w0 hw0 => ?_⟩
  · obtain ⟨ε, hε, S, hS, hJ⟩ := h p hp u0 hu0
    have hpS : p ∈ S := mem_of_mem_nhdsWithin hp hS
    exact ((hJ.1 p hpS).contDiffWithinAt (mem_Jloc_self hu0 hε)).mono_of_mem_nhdsWithin
      (Jloc_mem_nhdsWithin hε)
  · obtain ⟨ε, hε, S, hS, hJ⟩ := h w0.1 hw0.1 w0.2 hw0.2
    have hpS : w0.1 ∈ S := mem_of_mem_nhdsWithin hw0.1 hS
    have hJm : Jloc T w0.2 ε ∈ 𝓝[Icc 0 T] w0.2 := Jloc_mem_nhdsWithin hε
    have hSJ : S ×ˢ Jloc T w0.2 ε ∈ 𝓝[P ×ˢ Icc 0 T] w0 := by
      rw [nhdsWithin_prod_eq]; exact prod_mem_prod hS hJm
    have hcw : ContinuousWithinAt (fun w : Q × ℝ => iteratedDerivWithin j (φ w.1) (Jloc T w0.2 ε) w.2)
        (S ×ˢ Jloc T w0.2 ε) w0 := (hJ.2 j hj) w0 ⟨hpS, mem_Jloc_self hw0.2 hε⟩
    have hcw' := hcw.mono_of_mem_nhdsWithin hSJ
    refine hcw'.congr_of_eventuallyEq ?_ ?_
    · have hA : S ×ˢ Ioo (w0.2 - ε) (w0.2 + ε) ∈ 𝓝[P ×ˢ Icc 0 T] w0 := by
        rw [nhdsWithin_prod_eq]
        exact prod_mem_prod hS (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)))
      filter_upwards [hA, self_mem_nhdsWithin] with w hwA hwP
      have hnb : Icc (w0.2 - ε) (w0.2 + ε) ∈ 𝓝[Icc 0 T] w.2 :=
        nhdsWithin_le_nhds (Icc_mem_nhds hwA.2.1 hwA.2.2)
      have := iteratedFDerivWithin_inter' (𝕜 := ℝ) (f := φ w.1) (n := j) hnb
      rw [← Jloc_eq] at this
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, this]
    · have hx := mem_Jloc_self hw0.2 hε
      have hnb : Icc (w0.2 - ε) (w0.2 + ε) ∈ 𝓝[Icc 0 T] w0.2 :=
        nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
      have := iteratedFDerivWithin_inter' (𝕜 := ℝ) (f := φ w0.1) (n := j) hnb
      rw [← Jloc_eq] at this
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, this]

/-- A jet family in the parameter `μ` is one in `(μ, X)`. -/
lemma JetFam.of_fst {Par : Type*} [TopologicalSpace Par] {K : Set Par} {k : ℕ} {f : Par → ℝ → ℝ}
    {J : Set ℝ} (h : JetFam K J k f) (D : Set ℝ) :
    JetFam (K ×ˢ D) J k (fun p : Par × ℝ => f p.1) := by
  refine ⟨fun p hp => h.1 p.1 hp.1, fun j hj => ?_⟩
  have := (h.2 j hj).comp (continuous_fst.prodMap continuous_id).continuousOn
    (fun (w : (Par × ℝ) × ℝ) (hw : w ∈ (K ×ˢ D) ×ˢ J) => (⟨hw.1.1, hw.2⟩ : w.1.1 ∈ K ∧ w.2 ∈ J))
  exact this

end Local

section Raw

variable {Par : Type*} [TopologicalSpace Par]

omit [TopologicalSpace Par] in
/-- `G_0 > 0` on `[0, L]` for `μ ∈ K` (from `HypOn`). -/
lemma bulk_G_pos {F : SymbolFamily Par} {K : Set Par} (hhyp : HypOn F K) {μ : Par} (hμ : μ ∈ K)
    {s : ℝ} (hs : s ∈ Icc 0 F.L) : 0 < F.G 0 μ s := by
  obtain ⟨g, hg⟩ := hhyp
  exact lt_of_lt_of_le (hg μ hμ).gstar_pos ((hg μ hμ).G0_lb s hs)

/-- **The symbol `q` is a jet family** of the order of `PrincipalReg F K r`. -/
lemma bulkQRaw_jets {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ} {r : ℕ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K r)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L) :
    JetFam (K ×ˢ Icc Jlo Jhi) (Icc 0 (c + σ)) r (fun p u => bulkQRaw F p.1 p.2 u) := by
  have hctop : 0 < c + σ := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hJ : UniqueDiffOn ℝ (Icc 0 (c + σ)) := uniqueDiffOn_Icc hctop
  have hJL : UniqueDiffOn ℝ (Icc 0 F.L) := uniqueDiffOn_Icc F.L_pos
  have hsub : Icc 0 (c + σ) ⊆ Icc 0 F.L := Icc_subset_Icc le_rfl hgeom.2.2.2.le
  have hG : JetFam (K ×ˢ Icc Jlo Jhi) (Icc 0 (c + σ)) r (fun p u => F.G 0 p.1 u) :=
    (JetFam.restrict (hreg.1 : JetFam K (Icc 0 F.L) r (F.G 0)) hJL hJ hsub).of_fst _
  have hB : JetFam (K ×ˢ Icc Jlo Jhi) (Icc 0 (c + σ)) r (fun p u => F.B 0 p.1 u) :=
    (JetFam.restrict (hreg.2 : JetFam K (Icc 0 F.L) r (F.B 0)) hJL hJ hsub).of_fst _
  let Θ : (Fin 4 → ℝ) → ℝ := fun z => (z 0 - z 1) / Real.sqrt ((F.L - z 2) * z 3)
  let W : Set (Fin 4 → ℝ) := {z | 0 < (F.L - z 2) * z 3}
  have hW : IsOpen W := isOpen_lt continuous_const (by fun_prop)
  have hΘ : ContDiffOn ℝ r Θ W := by
    refine ContDiffOn.div (by fun_prop) ?_ (fun z hz => (Real.sqrt_pos.mpr hz).ne')
    exact ContDiffOn.sqrt (by fun_prop) (fun z hz => hz.ne')
  let φ : Fin 4 → (Par × ℝ) → ℝ → ℝ :=
    ![fun p _ => p.2, fun p u => F.B 0 p.1 u, fun _ u => u, fun p u => F.G 0 p.1 u]
  have hφ : ∀ i, JetFam (K ×ˢ Icc Jlo Jhi) (Icc 0 (c + σ)) r (φ i) := by
    intro i; fin_cases i
    · exact JetFam.const hJ (c := fun p : Par × ℝ => p.2) continuousOn_snd r
    · exact hB
    · exact JetFam.id hJ r
    · exact hG
  have hmem : ∀ p ∈ K ×ˢ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), (fun i => φ i p u) ∈ W := by
    intro p hp u hu
    show 0 < (F.L - u) * F.G 0 p.1 u
    exact mul_pos (by linarith [hu.2, hgeom.2.2.2]) (bulk_G_pos hhyp hp.1 (hsub hu))
  exact (JetFam.comp hJ r hW hΘ hφ hmem).congr fun p _ u _ => rfl

end Raw

section Model

/-! ### The model functions are `C^n` for every `n` -/

/-- `Lfun` is `C^n` jointly in `(x, ρ, y)` on `omegaH`. -/
lemma Lfun_contDiffOn (n : ℕ) : ContDiffOn ℝ n (fun q : ℝ × ℝ × ℝ => Lfun q.1 q.2.1 q.2.2) omegaH := by
  have hint_cd : ContDiffOn ℝ n (fun q : ℝ × ℝ × ℝ => ∫ t in (0 : ℝ)..1, Real.sqrt (Hfac q.1 q.2.1 (t * q.2.2))) omegaH := by
    have hrew : (fun q : ℝ × ℝ × ℝ => ∫ t in (0 : ℝ)..1, Real.sqrt (Hfac q.1 q.2.1 (t * q.2.2))) =
        fun q : ℝ × ℝ × ℝ => ∫ t in Ioc (0 : ℝ) 1, Real.sqrt (Hfac q.1 q.2.1 (t * q.2.2)) := by
      ext q; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [hrew]
    refine ContDiffOn.parametric_integral isOpen_omegaH isCompact_Icc Ioc_subset_Icc_self ?_ (by simp)
    have hH_cd : ContDiffOn ℝ n (fun p : (ℝ × ℝ × ℝ) × ℝ => Hfac p.1.1 p.1.2.1 (p.2 * p.1.2.2)) (omegaH ×ˢ Icc 0 1) := by
      unfold Hfac; fun_prop
    exact hH_cd.sqrt (fun p hp => (hp.1 p.2 hp.2).ne')
  unfold Lfun
  exact ((contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)).div_const 2).mul hint_cd

/-- `PhiH` is `C^n` jointly in `(x, ρ, w)` on `omegaH`. -/
lemma PhiH_contDiffOn (n : ℕ) : ContDiffOn ℝ n (fun q : ℝ × ℝ × ℝ => PhiH q.1 q.2.1 q.2.2) omegaH := by
  have hint_cd : ContDiffOn ℝ n (fun q : ℝ × ℝ × ℝ => ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (Hfac q.1 q.2.1 (t * q.2.2))) omegaH := by
    have hrew : (fun q : ℝ × ℝ × ℝ => ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (Hfac q.1 q.2.1 (t * q.2.2))) =
        fun q : ℝ × ℝ × ℝ => ∫ t in Ioc (0 : ℝ) 1, 1 / Real.sqrt (Hfac q.1 q.2.1 (t * q.2.2)) := by
      ext q; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [hrew]
    refine ContDiffOn.parametric_integral isOpen_omegaH isCompact_Icc Ioc_subset_Icc_self ?_ (by simp)
    have hH_cd : ContDiffOn ℝ n (fun p : (ℝ × ℝ × ℝ) × ℝ => Hfac p.1.1 p.1.2.1 (p.2 * p.1.2.2)) (omegaH ×ˢ Icc 0 1) := by
      unfold Hfac; fun_prop
    exact contDiffOn_const.div (hH_cd.sqrt (fun p hp => (hp.1 p.2 hp.2).ne'))
      (fun p hp => (Real.sqrt_pos.mpr (hp.1 p.2 hp.2)).ne')
  unfold PhiH
  exact (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)).mul hint_cd

/-- `Omod` is `C^n` on the open oscillatory region `{(u, z) | u > 0 ∧ |z| < 2 √u}`. -/
lemma Omod_contDiffOn (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => Omod p.1 p.2) {p : ℝ × ℝ | 0 < p.1 ∧ |p.2| < 2 * Real.sqrt p.1} := by
  intro p hp
  have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ |q.2| < 2 * Real.sqrt q.1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) (continuous_const.mul (Real.continuous_sqrt.comp continuous_fst)))
  refine ContDiffAt.contDiffWithinAt ?_
  have hev : (fun q : ℝ × ℝ => Omod q.1 q.2) =ᶠ[𝓝 p]
      (fun q : ℝ × ℝ => q.1 * (Real.arccos (q.2 / (2 * Real.sqrt q.1)) -
        (q.2 / (2 * Real.sqrt q.1)) * Real.sqrt (1 - (q.2 / (2 * Real.sqrt q.1)) ^ 2))) := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact Omod_eq_arccos hq.1 hq.2.le
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have ht_abs : |p.2 / (2 * Real.sqrt p.1)| < 1 := by
    have h2s : 0 < 2 * Real.sqrt p.1 := by have := hp.1; positivity
    rw [abs_div, abs_of_pos h2s, div_lt_one h2s]; exact hp.2
  have hsq1 : ContDiffAt ℝ n (fun q : ℝ × ℝ => Real.sqrt q.1) p :=
    contDiffAt_fst.sqrt hp.1.ne'
  have ht_cd : ContDiffAt ℝ n (fun q : ℝ × ℝ => q.2 / (2 * Real.sqrt q.1)) p :=
    contDiffAt_snd.div (contDiffAt_const.mul hsq1) (by have := hp.1; positivity)
  have h1mt : 0 < 1 - (p.2 / (2 * Real.sqrt p.1)) ^ 2 := by
    have := abs_lt.mp ht_abs; nlinarith only [this.1, this.2]
  have harc_base : ContDiffAt ℝ n Real.arccos (p.2 / (2 * Real.sqrt p.1)) :=
    Real.contDiffAt_arccos (abs_lt.mp ht_abs).1.ne' (abs_lt.mp ht_abs).2.ne
  have harc : ContDiffAt ℝ n (Real.arccos ∘ fun q : ℝ × ℝ => q.2 / (2 * Real.sqrt q.1)) p :=
    harc_base.comp p ht_cd
  have hsq2 : ContDiffAt ℝ n (fun q : ℝ × ℝ => Real.sqrt (1 - (q.2 / (2 * Real.sqrt q.1)) ^ 2)) p :=
    (contDiffAt_const.sub (ht_cd.pow 2)).sqrt h1mt.ne'
  exact contDiffAt_fst.mul (harc.sub (ht_cd.mul hsq2))

/-- `Ftilde` is `C^n` on the open forbidden region `{(u, z) | z > 0 ∧ 4 u < z^2}`. -/
lemma Ftilde_contDiffOn (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => Ftilde p.1 p.2) {p : ℝ × ℝ | 0 < p.2 ∧ 4 * p.1 < p.2 ^ 2} := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  unfold Ftilde
  have hsq : ContDiffAt ℝ n (fun q : ℝ × ℝ => Real.sqrt (q.2 ^ 2 - 4 * q.1)) p :=
    ((contDiffAt_snd.pow 2).sub (contDiffAt_const.mul contDiffAt_fst)).sqrt (by linarith [hp.2])
  have hlog : ContDiffAt ℝ n (fun q : ℝ × ℝ => Real.log (q.2 + Real.sqrt (q.2 ^ 2 - 4 * q.1))) p :=
    (contDiffAt_snd.add hsq).log (by have := hp.1; positivity : 0 < p.2 + Real.sqrt (p.2 ^ 2 - 4 * p.1)).ne'
  fun_prop

/-- `L_osc (u, q) = Real.arccos (q / (2 * √u))` is `C^n` on `{ (u, q) | 0 < u ∧ q^2 < 4 * u }`. -/
lemma arccos_div_two_sqrt_contDiffOn (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => Real.arccos (p.2 / (2 * Real.sqrt p.1)))
      {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < 4 * p.1} := by
  have hden : ContDiffOn ℝ n (fun p : ℝ × ℝ => 2 * Real.sqrt p.1)
      {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < 4 * p.1} :=
    contDiffOn_const.mul (contDiffOn_fst.sqrt (fun p hp => hp.1.ne'))
  have hrat : ContDiffOn ℝ n (fun p : ℝ × ℝ => p.2 / (2 * Real.sqrt p.1))
      {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < 4 * p.1} :=
    contDiffOn_snd.div hden (fun p hp => (by have := hp.1; positivity : 0 < 2 * Real.sqrt p.1).ne')
  intro p hp
  have hsq : (2 * Real.sqrt p.1) ^ 2 = 4 * p.1 := by rw [mul_pow, Real.sq_sqrt hp.1.le]; ring
  have hlt1 : |p.2 / (2 * Real.sqrt p.1)| < 1 := by
    rw [abs_div, abs_of_pos (by have := hp.1; positivity : 0 < 2 * Real.sqrt p.1), div_lt_one (by have := hp.1; positivity)]
    have h1 : |p.2| ^ 2 < (2 * Real.sqrt p.1) ^ 2 := by rw [sq_abs, hsq]; exact hp.2
    nlinarith only [h1, abs_nonneg p.2, Real.sqrt_nonneg p.1]
  have h1 : p.2 / (2 * Real.sqrt p.1) ≠ -1 := fun h => by rw [h] at hlt1; norm_num at hlt1
  have h2 : p.2 / (2 * Real.sqrt p.1) ≠ 1 := fun h => by rw [h] at hlt1; norm_num at hlt1
  have hrew : (fun q : ℝ × ℝ => Real.arccos (q.2 / (2 * Real.sqrt q.1))) =
      fun q : ℝ × ℝ => Real.pi / 2 - Real.arcsin (q.2 / (2 * Real.sqrt q.1)) := by
    ext q; exact Real.arccos_eq_pi_div_two_sub_arcsin _
  rw [hrew]
  have harcsin : ContDiffWithinAt ℝ n (fun q : ℝ × ℝ => Real.arcsin (q.2 / (2 * Real.sqrt q.1)))
      {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < 4 * p.1} p :=
    ContDiffAt.comp_contDiffWithinAt (g := Real.arcsin) p ((Real.contDiffAt_arcsin h1 h2).of_le le_top) (hrat p hp)
  exact contDiffWithinAt_const.sub harcsin

/-- `L_forb (u, q) = Real.log (q + √(q^2 - 4 u)) - Real.log 2` is `C^n` on `{ (u, q) | 0 < q ∧ 4 * u < q^2 }`. -/
lemma log_add_sqrt_sub_four_contDiffOn (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => Real.log (p.2 + Real.sqrt (p.2 ^ 2 - 4 * p.1)) - Real.log 2)
      {p : ℝ × ℝ | 0 < p.2 ∧ 4 * p.1 < p.2 ^ 2} := by
  have hrad : ContDiffOn ℝ n (fun p : ℝ × ℝ => p.2 ^ 2 - 4 * p.1)
      {p : ℝ × ℝ | 0 < p.2 ∧ 4 * p.1 < p.2 ^ 2} :=
    (contDiffOn_snd.pow 2).sub (contDiffOn_const.mul contDiffOn_fst)
  have hsq : ContDiffOn ℝ n (fun p : ℝ × ℝ => Real.sqrt (p.2 ^ 2 - 4 * p.1))
      {p : ℝ × ℝ | 0 < p.2 ∧ 4 * p.1 < p.2 ^ 2} :=
    hrad.sqrt (fun p hp => (sub_pos.mpr hp.2).ne')
  exact ((contDiffOn_snd.add hsq).log (fun p hp =>
    (by have := hp.1; linarith [Real.sqrt_nonneg (p.2 ^ 2 - 4 * p.1)] : 0 < p.2 + Real.sqrt (p.2 ^ 2 - 4 * p.1)).ne')).sub
    contDiffOn_const


end Model

section Helpers

/-- The partial derivative in the third slot of a differentiable `Φ : (Fin 3 → ℝ) → ℝ`. -/
lemma fderiv_pi_single_two {Φ : (Fin 3 → ℝ) → ℝ} {a b c d : ℝ} (hΦ : DifferentiableAt ℝ Φ ![a, b, c])
    (h : HasDerivAt (fun w => Φ ![a, b, w]) d c) : fderiv ℝ Φ ![a, b, c] (Pi.single 2 1) = d := by
  have hv : HasDerivAt (fun w : ℝ => (![a, b, w] : Fin 3 → ℝ)) (Pi.single 2 1) c := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_const c a
    · exact hasDerivAt_const c b
    · exact hasDerivAt_id' c
  have h2 := hΦ.hasFDerivAt.comp_hasDerivAt c hv
  exact h2.unique h

end Helpers

end FormalResearch.JacobiEigenvectors.Charts
