module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2TurningC4
public import FormalResearch.JacobiEigenvectors.Assembly.M2ParamInt
public import FormalResearch.JacobiEigenvectors.TheoremA.ActionDerivativeDt

/-!
# Paper J, Milestone M2 (part 3c): `BulkPhaseInputs.Sigma_reg` and `Sigma_bdd` at `M = 1`

Proves joint `C^3` regularity in `(X, t)` of `actionS0 Fz (μ, t) X` (for
`Fz := frozenFamily (truncSM G 1) 1`) through hard-edge turning-point collisions `u_- = 0` and
`u_+ = L`, with explicit `C^3` norm bound uniform over `μ ∈ K'`.

Route:
1. From `M2TurningC4`, `a(μ, p) = Fz.uMinus (μ, p.2) p.1` and `b(μ, p) = Fz.uPlus (μ, p.2) p.1` are
   `ContDiffOn ℝ 4` on the open rectangle `U = (Jlo - ε, Jhi + ε) × (-t_big, t_big)` and jointly
   continuous on `K' × U`.
2. Two-step Hadamard division (`hadamard_double_zero`, `M2ParamCalc`) factors
   `T^{(t)}(a(p) + (b(p) - a(p)) s; X) = s (1 - s) H(μ, p, s)` with `H > 0` on `K' × U × [0, 1]`
   and `H ∈ C^2(U)` with `H, D_p H, D_p^2 H` jointly continuous in `(μ, p, s)` (via
   `contDiffOn_weighted_intervalIntegral_C2` with weight `1`).
3. Substituting `u = a(p) + (b(p) - a(p)) s` in `actionS0_hasDerivAt_sym` and `actionS0_dt_sym`
   writes `∂_X S_0` and `∂_t S_0` as `∫_0^1 (√(s(1-s)))⁻¹ Φ(μ, p, s) ds` with `Φ ∈ C^2(U)`.
4. `contDiffOn_weighted_intervalIntegral_C2` (weight `(√(s(1-s)))⁻¹`) + `contDiffOn_C3_of_partials_C2`
   gives `ContDiffOn ℝ 3` of `(X, t) ↦ actionS0 Fz (μ, t) X` on `Q := [Jlo, Jhi] × [-t0, t0] ⊆ U`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology MeasureTheory FormalResearch.JacobiEigenvectors.Setting
  FormalResearch.JacobiEigenvectors.Charts

variable {Par : Type*} [TopologicalSpace Par]

/-! ### Exact `∂_X S_0` and `∂_t S_0` on the open rectangle `U` -/

/-- Exact `X`-partial derivative of `actionS0 Fz (μ, t) X` on `U`. -/
lemma actionS0_frozen_hasDerivAt_X {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (hsub : K' ⊆ K) (hD : DM G K 1)
    (hHfz : HypOn (frozenFamily (truncSM G 1) 1) (paramSet K' t_big))
    (hband : ∀ p ∈ paramSet K' t_big,
      (frozenFamily (truncSM G 1) 1).bandLo p < Jlo - ε ∧
      Jhi + ε < (frozenFamily (truncSM G 1) 1).bandHi p)
    {μ : Par} (hμ : μ ∈ K') {p : ℝ × ℝ} (hp : p ∈ Ioo (Jlo - ε) (Jhi + ε) ×ˢ Ioo (-t_big) t_big) :
    let Fz := frozenFamily (truncSM G 1) 1
    HasDerivAt (fun X => actionS0 Fz (μ, p.2) X)
      (-∫ u in (Fz.uMinus (μ, p.2) p.1)..(Fz.uPlus (μ, p.2) p.1),
        (Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 u))⁻¹) p.1 := by
  intro Fz
  obtain ⟨gstar, hHg⟩ := hHfz
  have hp_mem : (μ, p.2) ∈ paramSet K' t_big := ⟨hμ, Ioo_subset_Icc_self hp.2⟩
  have hreg := frozen_principalReg2 hsub hD hμ p.2
  have hb := hband _ hp_mem
  have h1 := actionS0_hasDerivAt_sym G.L_pos (hHg _ hp_mem) hreg.1 hreg.2
    (lt_trans hb.1 hp.1.1) (lt_trans hp.1.2 hb.2)
  have h2 := integral_zero_L_eq G.L_pos (hHg _ hp_mem) hreg.1 hreg.2
    (lt_trans hb.1 hp.1.1) (lt_trans hp.1.2 hb.2) (fun _ => (1 : ℝ))
  simp only [one_div] at h2
  rw [h2] at h1
  exact h1

/-- Exact `t`-partial derivative of `actionS0 Fz (μ, t) X` on `U`. -/
lemma actionS0_frozen_hasDerivAt_t {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (hsub : K' ⊆ K) (hD : DM G K 1)
    (hHfz : HypOn (frozenFamily (truncSM G 1) 1) (paramSet K' t_big))
    (hband : ∀ p ∈ paramSet K' t_big,
      (frozenFamily (truncSM G 1) 1).bandLo p < Jlo - ε ∧
      Jhi + ε < (frozenFamily (truncSM G 1) 1).bandHi p)
    {μ : Par} (hμ : μ ∈ K') {p : ℝ × ℝ} (hp : p ∈ Ioo (Jlo - ε) (Jhi + ε) ×ˢ Ioo (-t_big) t_big) :
    let Fz := frozenFamily (truncSM G 1) 1
    HasDerivAt (fun τ => actionS0 Fz (μ, τ) p.1)
      (∫ u in (Fz.uMinus (μ, p.2) p.1)..(Fz.uPlus (μ, p.2) p.1),
        (G.B 1 μ u + (p.1 - Fz.B 0 (μ, p.2) u) * G.G 1 μ u / (2 * Fz.G 0 (μ, p.2) u)) /
          Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 u)) p.2 := by
  intro Fz
  obtain ⟨gstar, hHg⟩ := hHfz
  have hp_mem : (μ, p.2) ∈ paramSet K' t_big := ⟨hμ, Ioo_subset_Icc_self hp.2⟩
  have hreg := frozen_principalReg2 hsub hD hμ p.2
  have hG1 : ContDiffOn ℝ 1 (G.G 1 μ) (Icc 0 G.L) :=
    ((hD.reg 1 le_rfl).1.1 μ (hsub hμ)).of_le (by norm_num [regBudget])
  have hB1 : ContDiffOn ℝ 1 (G.B 1 μ) (Icc 0 G.L) :=
    ((hD.reg 1 le_rfl).2.1 μ (hsub hμ)).of_le (by norm_num [regBudget])
  have hb := hband _ hp_mem
  have hdt := actionS0_dt_sym G.L_pos (hHg _ hp_mem) hreg.1 hreg.2 hG1 hB1
    (lt_trans hb.1 hp.1.1) (lt_trans hp.1.2 hb.2)
  have h2 := integral_zero_L_eq G.L_pos (hHg _ hp_mem) hreg.1 hreg.2
    (lt_trans hb.1 hp.1.1) (lt_trans hp.1.2 hb.2)
    (fun u => G.B 1 μ u + (p.1 - Fz.B 0 (μ, p.2) u) * G.G 1 μ u / (2 * Fz.G 0 (μ, p.2) u))
  rw [h2] at hdt
  have hcomp : HasDerivAt
      (fun τ => ∫ u in (0 : ℝ)..G.L, Real.arccos ((p.1 - (Fz.B 0 (μ, p.2) u + (τ - p.2) * G.B 1 μ u)) /
        (2 * Real.sqrt (E0 G.L (fun v => Fz.G 0 (μ, p.2) v + (τ - p.2) * G.G 1 μ v) u))))
      (∫ u in (Fz.uMinus (μ, p.2) p.1)..(Fz.uPlus (μ, p.2) p.1),
        (G.B 1 μ u + (p.1 - Fz.B 0 (μ, p.2) u) * G.G 1 μ u / (2 * Fz.G 0 (μ, p.2) u)) /
          Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 u)) p.2 := by
    have h := HasDerivAt.comp (h := fun τ => τ - p.2) p.2
      (by simpa only [sub_self] using hdt) ((hasDerivAt_id p.2).sub_const p.2)
    rw [mul_one] at h
    exact h
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)
  unfold actionS0
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hB : Fz.B 0 (μ, p.2) u + (τ - p.2) * G.B 1 μ u = Fz.B 0 (μ, τ) u := by
    rw [frozen_truncSM_B0, frozen_truncSM_B0]; ring
  have hG : (fun v => Fz.G 0 (μ, p.2) v + (τ - p.2) * G.G 1 μ v) = Fz.G 0 (μ, τ) := by
    funext v; rw [frozen_truncSM_G0, frozen_truncSM_G0]; ring
  rw [hB, hG]; rfl

/-! ### Hadamard quotient `H_Te` and its `C^2` regularity -/

/-- The Hadamard quotient `H(μ, p, s)` such that `TeExt G μ p (a + (b - a) s) = s (1 - s) H(μ, p, s)`. -/
def hadamardH (G : SymbolFamily Par) (μ : Par) (p : ℝ × ℝ) (s : ℝ) : ℝ :=
  let Fz := frozenFamily (truncSM G 1) 1
  let a := Fz.uMinus (μ, p.2) p.1
  let b := Fz.uPlus (μ, p.2) p.1
  ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1,
    -(τ * (b - a) ^ 2 * deriv (deriv (fun w => TeExt G μ p w)) (a + (b - a) * (τ * (1 - σ * (1 - s)))))

/-- Exact Hadamard factorization `T(a + (b - a) s) = s * (1 - s) * hadamardH G μ p s` on `[0, 1]`. -/
lemma hadamardH_factor {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (hsub : K' ⊆ K) (hD : DM G K 1)
    (hHfz : HypOn (frozenFamily (truncSM G 1) 1) (paramSet K' t_big))
    (hband : ∀ p ∈ paramSet K' t_big,
      (frozenFamily (truncSM G 1) 1).bandLo p < Jlo - ε ∧
      Jhi + ε < (frozenFamily (truncSM G 1) 1).bandHi p)
    {μ : Par} (hμ : μ ∈ K') {p : ℝ × ℝ} (hp : p ∈ Ioo (Jlo - ε) (Jhi + ε) ×ˢ Ioo (-t_big) t_big)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    let Fz := frozenFamily (truncSM G 1) 1
    let a := Fz.uMinus (μ, p.2) p.1
    let b := Fz.uPlus (μ, p.2) p.1
    Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 (a + (b - a) * s) =
      s * (1 - s) * hadamardH G μ p s := by
  intro Fz a b
  obtain ⟨gstar, hHg⟩ := hHfz
  have hp_mem : (μ, p.2) ∈ paramSet K' t_big := ⟨hμ, Ioo_subset_Icc_self hp.2⟩
  have hreg := frozen_principalReg2 hsub hD hμ p.2
  have hb := hband _ hp_mem
  obtain ⟨a0, b0, ha0, hab0, hb0, ha_eq, hb_eq, hza0, hzb0, -, -, -, -⟩ :=
    base_data G.L_pos (hHg _ hp_mem) hreg.1 hreg.2 (lt_trans hb.1 hp.1.1) (lt_trans hp.1.2 hb.2)
  have ha_eq' : a0 = a := ha_eq
  have hb_eq' : b0 = b := hb_eq
  subst ha_eq'; subst hb_eq'
  have hba_pos : 0 < b - a := by linarith
  set f : ℝ → ℝ := fun w => TeExt G μ p (a + (b - a) * w)
  have hTe_cd := TeExt_contDiffOn hD (hsub hμ)
  -- Open interval `V ⊇ [0, 1]` mapped into `(-(L/16), L + L/16)`
  set δv : ℝ := G.L / (32 * (b - a))
  have hδv_pos : 0 < δv := by have := G.L_pos; positivity
  set V : Set ℝ := Ioo (-δv) (1 + δv)
  have hV_open : IsOpen V := isOpen_Ioo
  have hV_sub : Icc (0 : ℝ) 1 ⊆ V := fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hV_maps : MapsTo (fun w => (p, a + (b - a) * w)) V (univ ×ˢ Ioo (-(G.L / 16)) (G.L + G.L / 16)) := by
    intro w hw
    have h1 : (b - a) * δv = G.L / 32 := by dsimp only [δv]; field_simp [hba_pos.ne']
    have hlo : -(G.L / 16) < a + (b - a) * w := by nlinarith only [ha0, hw.1, h1, G.L_pos, hba_pos]
    have hhi : a + (b - a) * w < G.L + G.L / 16 := by nlinarith only [hb0, hw.2, h1, G.L_pos, hba_pos]
    exact ⟨trivial, ⟨hlo, hhi⟩⟩
  have hf_cd : ContDiffOn ℝ 2 f V :=
    ((hTe_cd.of_le (by norm_num)).comp
      (contDiffOn_const.prodMk (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))) hV_maps)
  have hf0 : f 0 = 0 := by
    dsimp only [f]; rw [mul_zero, add_zero, TeExt_eq_Tfun G μ p ⟨ha0, by linarith⟩]; exact hza0
  have hf1 : f 1 = 0 := by
    dsimp only [f]; rw [mul_one, add_sub_cancel, TeExt_eq_Tfun G μ p ⟨by linarith, hb0⟩]; exact hzb0
  have hhad := hadamard_double_zero hV_open hV_sub hf_cd hf0 hf1 hs
  have hu_mem : a + (b - a) * s ∈ Icc 0 G.L := ⟨by nlinarith only [ha0, hba_pos, hs.1], by nlinarith only [hb0, hba_pos, hs.2]⟩
  rw [← TeExt_eq_Tfun G μ p hu_mem]
  change f s = s * (1 - s) * hadamardH G μ p s
  rw [hhad]
  congr 1
  refine intervalIntegral.integral_congr fun σ hσ => intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le zero_le_one] at hσ hτ
  set w := τ * (1 - σ * (1 - s))
  have hw_mem : w ∈ Icc (0 : ℝ) 1 := by
    have h0 : 0 ≤ 1 - σ * (1 - s) := by nlinarith only [hσ.1, hσ.2, hs.1, hs.2]
    have h1 : 1 - σ * (1 - s) ≤ 1 := by nlinarith only [hσ.1, hσ.2, hs.1, hs.2]
    exact ⟨mul_nonneg hτ.1 h0, by nlinarith only [hτ.1, hτ.2, h0, h1]⟩
  -- Chain rule: `deriv (deriv f) w = (b - a)^2 * deriv (deriv (TeExt G μ p)) (a + (b - a) * w)`
  have hTe_u : ContDiffOn ℝ 2 (fun u => TeExt G μ p u) (Ioo (-(G.L / 16)) (G.L + G.L / 16)) :=
    (hTe_cd.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) fun u hu => ⟨trivial, hu⟩
  have hd1 : ∀ x ∈ V, deriv f x = (b - a) * deriv (fun u => TeExt G μ p u) (a + (b - a) * x) := by
    intro x hx
    have hux : a + (b - a) * x ∈ Ioo (-(G.L / 16)) (G.L + G.L / 16) := (hV_maps hx).2
    have hd := ((hTe_u.of_le (by norm_num)).differentiableOn one_ne_zero _ hux).differentiableAt
      (isOpen_Ioo.mem_nhds hux) |>.hasDerivAt
    have hlin : HasDerivAt (fun y => a + (b - a) * y) (b - a) x := by
      simpa using ((hasDerivAt_id x).const_mul (b - a)).const_add a
    exact (hd.comp x hlin).deriv.trans (mul_comm _ _)
  have hd2 : deriv (deriv f) w = (b - a) ^ 2 * deriv (deriv (fun u => TeExt G μ p u)) (a + (b - a) * w) := by
    have heq : deriv f =ᶠ[𝓝 w] fun x => (b - a) * deriv (fun u => TeExt G μ p u) (a + (b - a) * x) := by
      filter_upwards [hV_open.mem_nhds (hV_sub hw_mem)] with x hx; exact hd1 x hx
    rw [heq.deriv_eq]
    have huw : a + (b - a) * w ∈ Ioo (-(G.L / 16)) (G.L + G.L / 16) := (hV_maps (hV_sub hw_mem)).2
    have hTe_d1 : ContDiffOn ℝ 1 (deriv (fun u => TeExt G μ p u)) (Ioo (-(G.L / 16)) (G.L + G.L / 16)) :=
      hTe_u.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hd := (hTe_d1.differentiableOn one_ne_zero _ huw).differentiableAt (isOpen_Ioo.mem_nhds huw) |>.hasDerivAt
    have hlin : HasDerivAt (fun y => a + (b - a) * y) (b - a) w := by
      simpa using ((hasDerivAt_id w).const_mul (b - a)).const_add a
    have hd_all := (hd.comp w hlin).const_mul (b - a)
    exact hd_all.deriv.trans (by ring)
  rw [hd2]; ring

/-- Strict positivity of `hadamardH G μ p s` everywhere on `U × [0, 1]`, including the endpoints `s = 0, 1`. -/
lemma hadamardH_pos {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (hsub : K' ⊆ K) (hD : DM G K 1)
    (hHfz : HypOn (frozenFamily (truncSM G 1) 1) (paramSet K' t_big))
    (hband : ∀ p ∈ paramSet K' t_big,
      (frozenFamily (truncSM G 1) 1).bandLo p < Jlo - ε ∧
      Jhi + ε < (frozenFamily (truncSM G 1) 1).bandHi p)
    {μ : Par} (hμ : μ ∈ K') {p : ℝ × ℝ} (hp : p ∈ Ioo (Jlo - ε) (Jhi + ε) ×ˢ Ioo (-t_big) t_big)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < hadamardH G μ p s := by
  set Fz := frozenFamily (truncSM G 1) 1
  obtain ⟨gstar, hHg⟩ := hHfz
  have hp_mem : (μ, p.2) ∈ paramSet K' t_big := ⟨hμ, Ioo_subset_Icc_self hp.2⟩
  have hreg := frozen_principalReg2 hsub hD hμ p.2
  have hb := hband _ hp_mem
  obtain ⟨a0, b0, ha0, hab0, hb0, ha_eq, hb_eq, hza0, hzb0, -, hpos0, hda0, hdb0⟩ :=
    base_data G.L_pos (hHg _ hp_mem) hreg.1 hreg.2 (lt_trans hb.1 hp.1.1) (lt_trans hp.1.2 hb.2)
  set a := Fz.uMinus (μ, p.2) p.1
  set b := Fz.uPlus (μ, p.2) p.1
  have ha_e : a0 = a := ha_eq
  have hb_e : b0 = b := hb_eq
  subst ha_e; subst hb_e
  have hba_pos : 0 < b - a := by linarith
  by_cases hs0 : s = 0
  · -- At `s = 0`: `hadamardH G μ p 0 = (b - a) * T'(a) > 0`
    subst hs0
    have hcont : ContinuousOn (fun x => hadamardH G μ p x) (Icc 0 1) := by
      have hTe_cd := TeExt_contDiffOn hD (hsub hμ)
      have hTe_u : ContDiffOn ℝ 2 (fun u => TeExt G μ p u) (Ioo (-(G.L / 16)) (G.L + G.L / 16)) :=
        (hTe_cd.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) fun u hu => ⟨trivial, hu⟩
      have hT2c : ContinuousOn (deriv (deriv (fun u => TeExt G μ p u))) (Icc 0 G.L) :=
        ((hTe_u.deriv_of_isOpen isOpen_Ioo (by norm_num)).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono
          (fun u hu => ⟨by linarith [hu.1, G.L_pos], by linarith [hu.2, G.L_pos]⟩)
      -- Use continuity of the nested parametric integral on `[0, 1]`
      set φ : ℝ → ℝ → ℝ → ℝ := fun x σ τ =>
        -(τ * (b - a) ^ 2 * deriv (deriv (fun u => TeExt G μ p u))
          (max 0 (min (a + (b - a) * (τ * (1 - σ * (1 - x)))) G.L)))
      have hφ_c : Continuous (fun q : (ℝ × ℝ) × ℝ => φ q.1.1 q.1.2 q.2) := by
        have harg : Continuous (fun q : (ℝ × ℝ) × ℝ =>
            max (0 : ℝ) (min (a + (b - a) * (q.2 * (1 - q.1.2 * (1 - q.1.1)))) G.L)) := by fun_prop
        exact ((continuous_snd.mul (continuous_const (y := (b - a) ^ 2))).mul (hT2c.comp_continuous harg fun q =>
          ⟨le_max_left _ _, max_le G.L_pos.le (min_le_right _ _)⟩)).neg.congr fun q => by
            dsimp only [φ, Pi.neg_apply, Pi.mul_apply, Function.comp_apply]
      have hinner : Continuous (fun q : ℝ × ℝ => ∫ τ in (0 : ℝ)..1, φ q.1 q.2 τ) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hφ_c (0 : ℝ) 1
      have houter : Continuous (fun x : ℝ => ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, φ x σ τ) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hinner (0 : ℝ) 1
      refine houter.continuousOn.congr fun x hx => intervalIntegral.integral_congr fun σ hσ =>
        intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le zero_le_one] at hσ hτ
      have hw0 : 0 ≤ τ * (1 - σ * (1 - x)) := mul_nonneg hτ.1 (by nlinarith only [hσ.1, hσ.2, hx.1, hx.2])
      have hw1 : τ * (1 - σ * (1 - x)) ≤ 1 := by
        have h1 : 0 ≤ 1 - σ * (1 - x) := by nlinarith only [hσ.1, hσ.2, hx.1, hx.2]
        have h2 : 1 - σ * (1 - x) ≤ 1 := by nlinarith only [hσ.1, hσ.2, hx.1, hx.2]
        nlinarith only [hτ.1, hτ.2, h1, h2]
      have hu0 : 0 ≤ a + (b - a) * (τ * (1 - σ * (1 - x))) := by nlinarith only [ha0, hba_pos, hw0]
      have huL : a + (b - a) * (τ * (1 - σ * (1 - x))) ≤ G.L := by nlinarith only [hb0, hba_pos, hw1]
      dsimp only [φ]; rw [min_eq_left huL, max_eq_right hu0]
    -- Limit of `T(a + (b-a)x) / (x (1-x))` as `x → 0+` is `(b-a) * T'(a)`
    have htend1 : Tendsto (fun x => hadamardH G μ p x) (𝓝[>] 0) (𝓝 (hadamardH G μ p 0)) :=
      (hcont 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono 0 fun x hx => by
        -- we'll intersect with `Ioo 0 1` below
        exact hx) |> fun _ =>
        ((hcont 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)) |>.mono_left
          (nhdsWithin_le_iff.mpr (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one) |> fun h =>
            Filter.inter_mem self_mem_nhdsWithin h))
    have hderiv_a : HasDerivWithinAt (fun x => Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 (a + (b - a) * x))
        ((b - a) * (4 * E1G G.L (Fz.G 0 (μ, p.2)) a +
          2 * (p.1 - Fz.B 0 (μ, p.2) a) * derivWithin (Fz.B 0 (μ, p.2)) (Icc 0 G.L) a)) (Icc 0 1) 0 := by
      have hGd := (hreg.1.of_le (by norm_num)).differentiableOn one_ne_zero a ⟨ha0, by linarith⟩ |>.hasDerivWithinAt
      have hBd := (hreg.2.of_le (by norm_num)).differentiableOn one_ne_zero a ⟨ha0, by linarith⟩ |>.hasDerivWithinAt
      have hE := (((hasDerivWithinAt_id a (Icc 0 G.L)).mul
        ((hasDerivWithinAt_id a (Icc 0 G.L)).const_sub G.L)).mul hGd).const_mul 4
      have hQ := (hBd.const_sub p.1).pow 2
      have hT : HasDerivWithinAt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1)
          (4 * E1G G.L (Fz.G 0 (μ, p.2)) a +
            2 * (p.1 - Fz.B 0 (μ, p.2) a) * derivWithin (Fz.B 0 (μ, p.2)) (Icc 0 G.L) a) (Icc 0 G.L) a := by
        refine (hE.sub hQ).congr_deriv ?_
        unfold E1G; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.mul_apply, id_eq]; ring
      have hlin : HasDerivWithinAt (fun x => a + (b - a) * x) (b - a) (Icc 0 1) 0 := by
        simpa using ((hasDerivWithinAt_id 0 (Icc 0 1)).const_mul (b - a)).const_add a
      have hmaps : MapsTo (fun x => a + (b - a) * x) (Icc 0 1) (Icc 0 G.L) := fun x hx =>
        ⟨by nlinarith only [ha0, hba_pos, hx.1], by nlinarith only [hb0, hba_pos, hx.2]⟩
      have hT' : HasDerivWithinAt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1)
          (4 * E1G G.L (Fz.G 0 (μ, p.2)) a +
            2 * (p.1 - Fz.B 0 (μ, p.2) a) * derivWithin (Fz.B 0 (μ, p.2)) (Icc 0 G.L) a) (Icc 0 G.L) (a + (b - a) * 0) := by
        simpa only [mul_zero, add_zero] using hT
      have hcomp := hT'.comp 0 hlin hmaps
      exact hcomp.congr_deriv (mul_comm _ _)
    have htend2 : Tendsto (fun x => hadamardH G μ p x) (𝓝[>] 0)
        (𝓝 ((b - a) * (4 * E1G G.L (Fz.G 0 (μ, p.2)) a +
          2 * (p.1 - Fz.B 0 (μ, p.2) a) * derivWithin (Fz.B 0 (μ, p.2)) (Icc 0 G.L) a))) := by
      have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv_a).mono_left
        (nhdsWithin_mono 0 fun x hx => ⟨Ioo_subset_Icc_self hx, hx.1.ne'⟩)
      have hdiv : Tendsto (fun x : ℝ => (1 - x)⁻¹) (𝓝[Ioo 0 1] 0) (𝓝 1) := by
        have hc : ContinuousAt (fun x : ℝ => (1 - x)⁻¹) 0 :=
          (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)
        simpa only [sub_zero, inv_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hprod := hslope.mul hdiv
      rw [mul_one] at hprod
      have heq : (fun x => slope (fun x => Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 (a + (b - a) * x)) 0 x * (1 - x)⁻¹)
          =ᶠ[𝓝[Ioo 0 1] 0] fun x => hadamardH G μ p x := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [slope_def_field, mul_zero, add_zero, sub_zero, show Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 a = 0 from hza0,
          sub_zero, hadamardH_factor hsub hD ⟨gstar, hHg⟩ hband hμ hp (Ioo_subset_Icc_self hx)]
        have hx0 : x ≠ 0 := hx.1.ne'
        have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
        field_simp [hx0, hx1]
      exact (hprod.congr' heq).mono_left (nhdsWithin_le_iff.mpr
        (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))))
    have heq0 := tendsto_nhds_unique htend1 htend2
    rw [heq0]
    exact mul_pos hba_pos hda0
  · by_cases hs1 : s = 1
    · -- At `s = 1`: `hadamardH G μ p 1 = -(b - a) * T'(b) > 0`
      subst hs1
      have hcont : ContinuousOn (fun x => hadamardH G μ p x) (Icc 0 1) := by
        have hTe_cd := TeExt_contDiffOn hD (hsub hμ)
        have hTe_u : ContDiffOn ℝ 2 (fun u => TeExt G μ p u) (Ioo (-(G.L / 16)) (G.L + G.L / 16)) :=
          (hTe_cd.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) fun u hu => ⟨trivial, hu⟩
        have hT2c : ContinuousOn (deriv (deriv (fun u => TeExt G μ p u))) (Icc 0 G.L) :=
          ((hTe_u.deriv_of_isOpen isOpen_Ioo (by norm_num)).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono
            (fun u hu => ⟨by linarith [hu.1, G.L_pos], by linarith [hu.2, G.L_pos]⟩)
        set φ : ℝ → ℝ → ℝ → ℝ := fun x σ τ =>
          -(τ * (b - a) ^ 2 * deriv (deriv (fun u => TeExt G μ p u))
            (max 0 (min (a + (b - a) * (τ * (1 - σ * (1 - x)))) G.L)))
        have hφ_c : Continuous (fun q : (ℝ × ℝ) × ℝ => φ q.1.1 q.1.2 q.2) := by
          have harg : Continuous (fun q : (ℝ × ℝ) × ℝ =>
              max (0 : ℝ) (min (a + (b - a) * (q.2 * (1 - q.1.2 * (1 - q.1.1)))) G.L)) := by fun_prop
          exact ((continuous_snd.mul (continuous_const (y := (b - a) ^ 2))).mul (hT2c.comp_continuous harg fun q =>
            ⟨le_max_left _ _, max_le G.L_pos.le (min_le_right _ _)⟩)).neg.congr fun q => by
              dsimp only [φ, Pi.neg_apply, Pi.mul_apply, Function.comp_apply]
        have hinner : Continuous (fun q : ℝ × ℝ => ∫ τ in (0 : ℝ)..1, φ q.1 q.2 τ) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hφ_c (0 : ℝ) 1
        have houter : Continuous (fun x : ℝ => ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, φ x σ τ) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hinner (0 : ℝ) 1
        refine houter.continuousOn.congr fun x hx => intervalIntegral.integral_congr fun σ hσ =>
          intervalIntegral.integral_congr fun τ hτ => ?_
        rw [uIcc_of_le zero_le_one] at hσ hτ
        have hw0 : 0 ≤ τ * (1 - σ * (1 - x)) := mul_nonneg hτ.1 (by nlinarith only [hσ.1, hσ.2, hx.1, hx.2])
        have hw1 : τ * (1 - σ * (1 - x)) ≤ 1 := by
          have h1 : 0 ≤ 1 - σ * (1 - x) := by nlinarith only [hσ.1, hσ.2, hx.1, hx.2]
          have h2 : 1 - σ * (1 - x) ≤ 1 := by nlinarith only [hσ.1, hσ.2, hx.1, hx.2]
          nlinarith only [hτ.1, hτ.2, h1, h2]
        have hu0 : 0 ≤ a + (b - a) * (τ * (1 - σ * (1 - x))) := by nlinarith only [ha0, hba_pos, hw0]
        have huL : a + (b - a) * (τ * (1 - σ * (1 - x))) ≤ G.L := by nlinarith only [hb0, hba_pos, hw1]
        dsimp only [φ]; rw [min_eq_left huL, max_eq_right hu0]
      have htend1 : Tendsto (fun x => hadamardH G μ p x) (𝓝[<] 1) (𝓝 (hadamardH G μ p 1)) :=
        ((hcont 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self)).mono_left
          (nhdsWithin_le_iff.mpr (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin))
      have hderiv_b : HasDerivWithinAt (fun x => Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 (a + (b - a) * x))
          ((b - a) * (4 * E1G G.L (Fz.G 0 (μ, p.2)) b +
            2 * (p.1 - Fz.B 0 (μ, p.2) b) * derivWithin (Fz.B 0 (μ, p.2)) (Icc 0 G.L) b)) (Icc 0 1) 1 := by
        have hGd := (hreg.1.of_le (by norm_num)).differentiableOn one_ne_zero b ⟨by linarith, hb0⟩ |>.hasDerivWithinAt
        have hBd := (hreg.2.of_le (by norm_num)).differentiableOn one_ne_zero b ⟨by linarith, hb0⟩ |>.hasDerivWithinAt
        have hE := (((hasDerivWithinAt_id b (Icc 0 G.L)).mul
          ((hasDerivWithinAt_id b (Icc 0 G.L)).const_sub G.L)).mul hGd).const_mul 4
        have hQ := (hBd.const_sub p.1).pow 2
        have hT : HasDerivWithinAt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1)
            (4 * E1G G.L (Fz.G 0 (μ, p.2)) b +
              2 * (p.1 - Fz.B 0 (μ, p.2) b) * derivWithin (Fz.B 0 (μ, p.2)) (Icc 0 G.L) b) (Icc 0 G.L) b := by
          refine (hE.sub hQ).congr_deriv ?_
          unfold E1G; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.mul_apply, id_eq]; ring
        have hlin : HasDerivWithinAt (fun x => a + (b - a) * x) (b - a) (Icc 0 1) 1 := by
          simpa using ((hasDerivWithinAt_id 1 (Icc 0 1)).const_mul (b - a)).const_add a
        have hmaps : MapsTo (fun x => a + (b - a) * x) (Icc 0 1) (Icc 0 G.L) := fun x hx =>
          ⟨by nlinarith only [ha0, hba_pos, hx.1], by nlinarith only [hb0, hba_pos, hx.2]⟩
        have hT' : HasDerivWithinAt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1)
            (4 * E1G G.L (Fz.G 0 (μ, p.2)) b +
              2 * (p.1 - Fz.B 0 (μ, p.2) b) * derivWithin (Fz.B 0 (μ, p.2)) (Icc 0 G.L) b) (Icc 0 G.L) (a + (b - a) * 1) := by
          simpa only [mul_one, add_sub_cancel] using hT
        exact (hT'.comp 1 hlin hmaps).congr_deriv (mul_comm _ _)
      have htend2 : Tendsto (fun x => hadamardH G μ p x) (𝓝[<] 1)
          (𝓝 (-((b - a) * (4 * E1G G.L (Fz.G 0 (μ, p.2)) b +
            2 * (p.1 - Fz.B 0 (μ, p.2) b) * derivWithin (Fz.B 0 (μ, p.2)) (Icc 0 G.L) b)))) := by
        have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv_b).mono_left
          (nhdsWithin_mono 1 fun x hx => ⟨Ioo_subset_Icc_self hx, hx.2.ne⟩)
        have hdiv : Tendsto (fun x : ℝ => -(x⁻¹)) (𝓝[Ioo 0 1] 1) (𝓝 (-1)) := by
          have hc : ContinuousAt (fun x : ℝ => -(x⁻¹)) 1 := (continuousAt_id.inv₀ one_ne_zero).neg
          simpa only [inv_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hprod := hslope.mul hdiv
        rw [mul_neg_one] at hprod
        have heq : (fun x => slope (fun x => Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 (a + (b - a) * x)) 1 x * -(x⁻¹))
            =ᶠ[𝓝[Ioo 0 1] 1] fun x => hadamardH G μ p x := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          rw [slope_def_field, mul_one, add_sub_cancel,
            show Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 b = 0 from hzb0,
            sub_zero, hadamardH_factor hsub hD ⟨gstar, hHg⟩ hband hμ hp (Ioo_subset_Icc_self hx)]
          have hx0 : x ≠ 0 := hx.1.ne'
          have hx1 : x - 1 ≠ 0 := by linarith [hx.2]
          field_simp [hx0, hx1]; ring
        exact (hprod.congr' heq).mono_left (nhdsWithin_le_iff.mpr
          (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin))
      have heq1 := tendsto_nhds_unique htend1 htend2
      rw [heq1]
      nlinarith only [hba_pos, hdb0]
    · -- Interior `s ∈ (0, 1)`: `T(a + (b - a) s) > 0` and `s (1 - s) > 0`
      have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have h1s_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
      have hfac := hadamardH_factor hsub hD ⟨gstar, hHg⟩ hband hμ hp hs
      have hu_oo : a + (b - a) * s ∈ Ioo a b := ⟨by nlinarith only [hba_pos, hs_pos], by nlinarith only [hba_pos, h1s_pos]⟩
      have hTpos : 0 < Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 (a + (b - a) * s) := hpos0 _ hu_oo
      rw [hfac] at hTpos
      exact pos_of_mul_pos_right hTpos (mul_pos hs_pos h1s_pos).le

/-! ### `C^2` regularity of `hadamardH` and `C^3` regularity of `actionS0` -/

/-- Helper: second partial derivative in `u` of `TeExt G μ p u` is `C^2` jointly on
`univ ×ˢ Ioo (-(G.L / 16)) (G.L + G.L / 16)`. -/
private lemma TeExt_deriv2_contDiffOn {Par : Type*} [TopologicalSpace Par]
    {G : SymbolFamily Par} {K : Set Par}
    (hD : DM G K 1) {μ : Par} (hμ : μ ∈ K) :
    ContDiffOn ℝ 2 (fun q : (ℝ × ℝ) × ℝ => deriv (deriv (fun v => TeExt G μ q.1 v)) q.2)
      (Set.univ ×ˢ Ioo (-(G.L / 16)) (G.L + G.L / 16)) := by
  let W : Set ((ℝ × ℝ) × ℝ) := Set.univ ×ˢ Ioo (-(G.L / 16)) (G.L + G.L / 16)
  have hW : IsOpen W := isOpen_univ.prod isOpen_Ioo
  have hF : ContDiffOn ℝ 4 (fun q : (ℝ × ℝ) × ℝ => TeExt G μ q.1 q.2) W :=
    TeExt_contDiffOn hD hμ
  let e : (ℝ × ℝ) × ℝ := ((0, 0), 1)
  let F1 : (ℝ × ℝ) × ℝ → ℝ := fun q => fderiv ℝ (fun r : (ℝ × ℝ) × ℝ => TeExt G μ r.1 r.2) q e
  have hF1_cd : ContDiffOn ℝ 3 F1 W := by
    intro q hq
    have hd : ContDiffAt ℝ 3 (fderiv ℝ (fun r : (ℝ × ℝ) × ℝ => TeExt G μ r.1 r.2)) q :=
      (hF.contDiffAt (hW.mem_nhds hq)).fderiv_right (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)
    exact ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.contDiffAt.comp q hd).contDiffWithinAt
  have hF1_eq : ∀ q ∈ W, F1 q = deriv (fun v => TeExt G μ q.1 v) q.2 := by
    intro q hq
    have hd := (hF.contDiffAt (hW.mem_nhds hq)).differentiableAt (by norm_num) |>.hasFDerivAt
    have hin : HasDerivAt (fun v : ℝ => (q.1, v)) e q.2 := (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact (hd.comp_hasDerivAt q.2 hin).deriv.symm
  let F2 : (ℝ × ℝ) × ℝ → ℝ := fun q => fderiv ℝ F1 q e
  have hF2_cd : ContDiffOn ℝ 2 F2 W := by
    intro q hq
    have hd : ContDiffAt ℝ 2 (fderiv ℝ F1) q :=
      (hF1_cd.contDiffAt (hW.mem_nhds hq)).fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    exact ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.contDiffAt.comp q hd).contDiffWithinAt
  refine hF2_cd.congr fun q hq => ?_
  have hd : HasFDerivAt F1 (fderiv ℝ F1 q) (q.1, q.2) :=
    ((hF1_cd.contDiffAt (hW.mem_nhds hq)).differentiableAt (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
  have hin : HasDerivAt (fun v : ℝ => (q.1, v)) e q.2 := (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have hd1 : HasDerivAt (fun v => F1 (q.1, v)) (fderiv ℝ F1 q e) q.2 := hd.comp_hasDerivAt q.2 hin
  have heq : (fun v => deriv (fun w => TeExt G μ q.1 w) v) =ᶠ[𝓝 q.2] fun v => F1 (q.1, v) := by
    filter_upwards [isOpen_Ioo.mem_nhds hq.2] with v hv
    exact (hF1_eq (q.1, v) ⟨trivial, hv⟩).symm
  exact (hd1.congr_of_eventuallyEq heq).deriv

/-- `hadamardH G μ` is jointly `C^2` in `(p, s)` on `U ×ˢ Ioo (-1/128) (1 + 1/128)` for every
`μ ∈ K'`. -/
theorem hadamardH_contDiffOn_C2 {Par : Type*} [TopologicalSpace Par]
    {G : SymbolFamily Par} {K K' : Set Par} (hsub : K' ⊆ K)
    (hD : DM G K 1) {Jlo Jhi t_big ε : ℝ}
    (hH : HypOn (frozenFamily (truncSM G 1) 1) (paramSet K' t_big))
    (hband : ∀ p ∈ paramSet K' t_big,
      (frozenFamily (truncSM G 1) 1).bandLo p < Jlo - ε ∧
        Jhi + ε < (frozenFamily (truncSM G 1) 1).bandHi p)
    {μ : Par} (hμ : μ ∈ K') :
    ContDiffOn ℝ 2 (fun q : (ℝ × ℝ) × ℝ => hadamardH G μ q.1 q.2)
      ((Ioo (Jlo - ε) (Jhi + ε) ×ˢ Ioo (-t_big) t_big) ×ˢ Ioo (-(1 / 256 : ℝ)) (1 + 1 / 256)) := by
  let U : Set (ℝ × ℝ) := Ioo (Jlo - ε) (Jhi + ε) ×ˢ Ioo (-t_big) t_big
  let V : Set ℝ := Ioo (-(1 / 256 : ℝ)) (1 + 1 / 256)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hV : IsOpen V := isOpen_Ioo
  have hIV : Icc (0 : ℝ) 1 ⊆ V := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have ⟨ha_cd, hb_cd⟩ := turning_contDiffOn_C4 hsub hD hH hband hμ
  let Fz := frozenFamily (truncSM G 1) 1
  let a : ℝ × ℝ → ℝ := fun p => Fz.uMinus (μ, p.2) p.1
  let b : ℝ × ℝ → ℝ := fun p => Fz.uPlus (μ, p.2) p.1
  have hT2 := TeExt_deriv2_contDiffOn hD (hsub hμ)
  -- Check that `a p + (b p - a p) * (τ * (1 - σ * (1 - s)))` stays in `(-L/16, L + L/16)`
  have hmaps : ∀ p ∈ U, ∀ s ∈ V, ∀ σ ∈ V, ∀ τ ∈ V,
      a p + (b p - a p) * (τ * (1 - σ * (1 - s))) ∈ Ioo (-(G.L / 16)) (G.L + G.L / 16) := by
    intro p hp s hs σ hσ τ hτ
    have hμt : (μ, p.2) ∈ paramSet K' t_big := ⟨hμ, Ioo_subset_Icc_self hp.2⟩
    have hbp := hband _ hμt
    rcases hH with ⟨_, hHg⟩
    have hreg := frozen_principalReg2 hsub hD hμ p.2
    obtain ⟨a0, b0, ha0, hab0, hb0, ha_eq, hb_eq, -, -, -, -, -, -⟩ :=
      base_data G.L_pos (hHg _ hμt) hreg.1 hreg.2 (lt_trans hbp.1 hp.1.1) (lt_trans hp.1.2 hbp.2)
    have ha_eq' : a0 = a p := ha_eq
    have hb_eq' : b0 = b p := hb_eq
    have ha0' : 0 ≤ a p := ha_eq' ▸ ha0
    have hab : a p < b p := ha_eq' ▸ hb_eq' ▸ hab0
    have hbL : b p ≤ G.L := hb_eq' ▸ hb0
    have hba_pos : 0 < b p - a p := sub_pos.mpr hab
    have hba_le : b p - a p ≤ G.L := by linarith
    have hw_lo : -(1 / 32 : ℝ) < τ * (1 - σ * (1 - s)) := by
      have h1 : -(1 / 64 : ℝ) < 1 - σ * (1 - s) := by
        have hpos1 : 0 < (1 + 1 / 256 - σ) * (1 + 1 / 256 - (1 - s)) := by nlinarith only [hs.1, hσ.2]
        have hpos2 : 0 < (σ + 1 / 256) * ((1 - s) + 1 / 256) := by nlinarith only [hs.2, hσ.1]
        nlinarith only [hs.1, hs.2, hσ.1, hσ.2, hpos1, hpos2]
      have h2 : 1 - σ * (1 - s) < 1 + 1 / 64 := by
        have hpos1 : 0 < (1 + 1 / 256 - σ) * ((1 - s) + 1 / 256) := by nlinarith only [hs.2, hσ.2]
        have hpos2 : 0 < (σ + 1 / 256) * (1 + 1 / 256 - (1 - s)) := by nlinarith only [hs.1, hσ.1]
        nlinarith only [hs.1, hs.2, hσ.1, hσ.2, hpos1, hpos2]
      nlinarith only [hτ.1, hτ.2, h1, h2]
    have hw_hi : τ * (1 - σ * (1 - s)) < 1 + 1 / 32 := by
      have h1 : -(1 / 64 : ℝ) < 1 - σ * (1 - s) := by
        have hpos1 : 0 < (1 + 1 / 256 - σ) * (1 + 1 / 256 - (1 - s)) := by nlinarith only [hs.1, hσ.2]
        have hpos2 : 0 < (σ + 1 / 256) * ((1 - s) + 1 / 256) := by nlinarith only [hs.2, hσ.1]
        nlinarith only [hs.1, hs.2, hσ.1, hσ.2, hpos1, hpos2]
      have h2 : 1 - σ * (1 - s) < 1 + 1 / 64 := by
        have hpos1 : 0 < (1 + 1 / 256 - σ) * ((1 - s) + 1 / 256) := by nlinarith only [hs.2, hσ.2]
        have hpos2 : 0 < (σ + 1 / 256) * (1 + 1 / 256 - (1 - s)) := by nlinarith only [hs.1, hσ.1]
        nlinarith only [hs.1, hs.2, hσ.1, hσ.2, hpos1, hpos2]
      nlinarith only [hτ.1, hτ.2, h1, h2]
    constructor
    · nlinarith only [ha0', hba_pos, hba_le, hw_lo, G.L_pos]
    · nlinarith only [hbL, hba_pos, hba_le, hw_hi, G.L_pos]
  -- Inner integrand `Ψ2 : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ → ℝ`
  let Ψ2 : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ → ℝ := fun q =>
    -(q.2 * (b q.1.1.1 - a q.1.1.1) ^ 2 *
      deriv (deriv (fun v => TeExt G μ q.1.1.1 v))
        (a q.1.1.1 + (b q.1.1.1 - a q.1.1.1) * (q.2 * (1 - q.1.2 * (1 - q.1.1.2)))))
  have hΨ2_cd : ContDiffOn ℝ 2 Ψ2 (((U ×ˢ V) ×ˢ V) ×ˢ V) := by
    have hp2 : ContDiffOn ℝ 2 (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => q.1.1.1) (((U ×ˢ V) ×ˢ V) ×ˢ V) :=
      (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).contDiffOn
    have ha2 : ContDiffOn ℝ 2 (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => a q.1.1.1) (((U ×ˢ V) ×ˢ V) ×ˢ V) :=
      (ha_cd.of_le (by norm_num)).comp hp2 fun q hq => hq.1.1.1
    have hb2 : ContDiffOn ℝ 2 (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => b q.1.1.1) (((U ×ˢ V) ×ˢ V) ×ˢ V) :=
      (hb_cd.of_le (by norm_num)).comp hp2 fun q hq => hq.1.1.1
    have hτ2 : ContDiffOn ℝ 2 (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => q.2) (((U ×ˢ V) ×ˢ V) ×ˢ V) :=
      contDiff_snd.contDiffOn
    have hσ2 : ContDiffOn ℝ 2 (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => q.1.2) (((U ×ˢ V) ×ˢ V) ×ˢ V) :=
      (contDiff_snd.comp contDiff_fst).contDiffOn
    have hs2 : ContDiffOn ℝ 2 (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => q.1.1.2) (((U ×ˢ V) ×ˢ V) ×ˢ V) :=
      (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).contDiffOn
    have harg : ContDiffOn ℝ 2
        (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
          (q.1.1.1, a q.1.1.1 + (b q.1.1.1 - a q.1.1.1) * (q.2 * (1 - q.1.2 * (1 - q.1.1.2)))))
        (((U ×ˢ V) ×ˢ V) ×ˢ V) :=
      hp2.prodMk (ha2.add ((hb2.sub ha2).mul (hτ2.mul (contDiffOn_const.sub (hσ2.mul (contDiffOn_const.sub hs2))))))
    have hcomp := hT2.comp harg fun q hq => ⟨trivial, hmaps q.1.1.1 hq.1.1.1 q.1.1.2 hq.1.1.2 q.1.2 hq.1.2 q.2 hq.2⟩
    exact ((hτ2.mul ((hb2.sub ha2).pow 2)).mul hcomp).neg
  have hw1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  -- Integrate out `τ`
  have hΨ1_cd : ContDiffOn ℝ 2 (fun r : ((ℝ × ℝ) × ℝ) × ℝ => ∫ τ in (0 : ℝ)..1, (1 : ℝ) * Ψ2 (r, τ))
      ((U ×ˢ V) ×ˢ V) :=
    contDiffOn_weighted_intervalIntegral_C2_of_prod hw1 ((hU.prod hV).prod hV) hV hIV hΨ2_cd
  -- Integrate out `σ`
  have hΨ0_cd : ContDiffOn ℝ 2
      (fun q : (ℝ × ℝ) × ℝ => ∫ σ in (0 : ℝ)..1, (1 : ℝ) * ∫ τ in (0 : ℝ)..1, (1 : ℝ) * Ψ2 ((q, σ), τ))
      (U ×ˢ V) :=
    contDiffOn_weighted_intervalIntegral_C2_of_prod hw1 (hU.prod hV) hV hIV hΨ1_cd
  refine hΨ0_cd.congr fun q _ => ?_
  unfold hadamardH; simp only [one_mul, Ψ2, a, b, Fz]

/-- Joint `C^3` regularity of `(X, t) ↦ actionS0 (frozenFamily (truncSM G 1) 1) (μ, t) X` on
`[Jlo, Jhi] × [-t0, t0]`, proved unconditionally through hard-edge collisions under `DM G K 1`
and `HypOn` on an enlarged `t_big > t0`. -/
theorem actionS0_frozen_contDiffOn_C3 {Par : Type*} [TopologicalSpace Par]
    {G : SymbolFamily Par} {K K' : Set Par} (hsub : K' ⊆ K)
    (hD : DM G K 1) {Jlo Jhi t0 t_big ε : ℝ} (hε : 0 < ε) (ht0 : t0 < t_big)
    (hH : HypOn (frozenFamily (truncSM G 1) 1) (paramSet K' t_big))
    (hband : ∀ p ∈ paramSet K' t_big,
      (frozenFamily (truncSM G 1) 1).bandLo p < Jlo - ε ∧
        Jhi + ε < (frozenFamily (truncSM G 1) 1).bandHi p)
    {μ : Par} (hμ : μ ∈ K') :
    JetRegJ (fun X t => actionS0 (frozenFamily (truncSM G 1) 1) (μ, t) X) (Icc Jlo Jhi) t0 3 := by
  let Fz := frozenFamily (truncSM G 1) 1
  let U : Set (ℝ × ℝ) := Ioo (Jlo - ε) (Jhi + ε) ×ˢ Ioo (-t_big) t_big
  let V : Set ℝ := Ioo (-(1 / 256 : ℝ)) (1 + 1 / 256)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hV : IsOpen V := isOpen_Ioo
  have hKsub : Icc Jlo Jhi ×ˢ Icc (-t0) t0 ⊆ U := fun p hp =>
    ⟨⟨by linarith [hp.1.1, hε], by linarith [hp.1.2, hε]⟩,
      ⟨by linarith [hp.2.1, ht0], by linarith [hp.2.2, ht0]⟩⟩
  let a : ℝ × ℝ → ℝ := fun p => Fz.uMinus (μ, p.2) p.1
  let b : ℝ × ℝ → ℝ := fun p => Fz.uPlus (μ, p.2) p.1
  have ⟨ha_cd, hb_cd⟩ := turning_contDiffOn_C4 hsub hD hH hband hμ
  have hH_cd := hadamardH_contDiffOn_C2 hsub hD hH hband hμ
  -- Extended `G0, B0, G1, B1` via `hestenesBoth` (each `C^4` on `Ioo (-L/16) (L + L/16)`)
  have hG0e : ContDiffOn ℝ 4 (hestenesBoth G.L (G.G 0 μ)) (Ioo (-(G.L / 16)) (G.L + G.L / 16)) :=
    (hestenesBoth_contDiffOn G.L_pos ((hD.reg 0 (Nat.zero_le 1)).1.1 μ (hsub hμ) |>.of_le (by norm_num [regBudget]))).mono
      Ioo_subset_Icc_self
  have hB0e : ContDiffOn ℝ 4 (hestenesBoth G.L (G.B 0 μ)) (Ioo (-(G.L / 16)) (G.L + G.L / 16)) :=
    (hestenesBoth_contDiffOn G.L_pos ((hD.reg 0 (Nat.zero_le 1)).2.1 μ (hsub hμ) |>.of_le (by norm_num [regBudget]))).mono
      Ioo_subset_Icc_self
  have hG1e : ContDiffOn ℝ 4 (hestenesBoth G.L (G.G 1 μ)) (Ioo (-(G.L / 16)) (G.L + G.L / 16)) :=
    (hestenesBoth_contDiffOn G.L_pos ((hD.reg 1 le_rfl).1.1 μ (hsub hμ) |>.of_le (by norm_num [regBudget]))).mono
      Ioo_subset_Icc_self
  have hB1e : ContDiffOn ℝ 4 (hestenesBoth G.L (G.B 1 μ)) (Ioo (-(G.L / 16)) (G.L + G.L / 16)) :=
    (hestenesBoth_contDiffOn G.L_pos ((hD.reg 1 le_rfl).2.1 μ (hsub hμ) |>.of_le (by norm_num [regBudget]))).mono
      Ioo_subset_Icc_self
  -- Define `ΦX, Φt : (ℝ × ℝ) × ℝ → ℝ` matching `actionS0_frozen_hasDerivAt_X/t`
  let uOf : (ℝ × ℝ) × ℝ → ℝ := fun q => a q.1 + (b q.1 - a q.1) * q.2
  let GtExt : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    hestenesBoth G.L (G.G 0 μ) (uOf q) + q.1.2 * hestenesBoth G.L (G.G 1 μ) (uOf q)
  let BtExt : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    hestenesBoth G.L (G.B 0 μ) (uOf q) + q.1.2 * hestenesBoth G.L (G.B 1 μ) (uOf q)
  let ΦX : (ℝ × ℝ) × ℝ → ℝ := fun q => -(b q.1 - a q.1) / Real.sqrt (hadamardH G μ q.1 q.2)
  let Φt : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    (b q.1 - a q.1) *
      (hestenesBoth G.L (G.B 1 μ) (uOf q) +
        (q.1.1 - BtExt q) * hestenesBoth G.L (G.G 1 μ) (uOf q) / (2 * GtExt q)) /
      Real.sqrt (hadamardH G μ q.1 q.2)
  let fx : ℝ × ℝ → ℝ := fun p => ∫ s in (0 : ℝ)..1, (Real.sqrt (s * (1 - s)))⁻¹ * ΦX (p, s)
  let ft : ℝ × ℝ → ℝ := fun p => ∫ s in (0 : ℝ)..1, (Real.sqrt (s * (1 - s)))⁻¹ * Φt (p, s)
  -- Helper: `uOf q ∈ Ioo (-L/16) (L + L/16)` for `q ∈ U ×ˢ V`
  have huOf_maps : ∀ q ∈ U ×ˢ V, uOf q ∈ Ioo (-(G.L / 16)) (G.L + G.L / 16) := by
    intro q hq
    have hμt : (μ, q.1.2) ∈ paramSet K' t_big := ⟨hμ, Ioo_subset_Icc_self hq.1.2⟩
    have hbp := hband _ hμt
    rcases hH with ⟨_, hHg⟩
    have hreg := frozen_principalReg2 hsub hD hμ q.1.2
    obtain ⟨a0, b0, ha0, hab0, hb0, ha_eq, hb_eq, -, -, -, -, -, -⟩ :=
      base_data G.L_pos (hHg _ hμt) hreg.1 hreg.2 (lt_trans hbp.1 hq.1.1.1) (lt_trans hq.1.1.2 hbp.2)
    have ha_eq' : a0 = a q.1 := ha_eq
    have hb_eq' : b0 = b q.1 := hb_eq
    have ha0' : 0 ≤ a q.1 := ha_eq' ▸ ha0
    have hab : a q.1 < b q.1 := ha_eq' ▸ hb_eq' ▸ hab0
    have hbL : b q.1 ≤ G.L := hb_eq' ▸ hb0
    have hba_pos : 0 < b q.1 - a q.1 := sub_pos.mpr hab
    have hba_le : b q.1 - a q.1 ≤ G.L := by linarith
    dsimp only [uOf]
    exact ⟨by nlinarith only [ha0', hba_pos, hba_le, hq.2.1, G.L_pos],
      by nlinarith only [hbL, hba_pos, hba_le, hq.2.2, G.L_pos]⟩
  -- Helper: `fx` and `ft` match `actionS0_frozen_hasDerivAt_X/t`
  have hfx_eq : ∀ p ∈ U, fx p =
      -∫ u in a p..b p, (Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 u))⁻¹ := by
    intro p hp
    have hμt : (μ, p.2) ∈ paramSet K' t_big := ⟨hμ, Ioo_subset_Icc_self hp.2⟩
    have hbp := hband _ hμt
    rcases hH with ⟨_, hHg⟩
    have hreg := frozen_principalReg2 hsub hD hμ p.2
    obtain ⟨a0, b0, ha0, hab0, hb0, ha_eq, hb_eq, -, -, -, -, -, -⟩ :=
      base_data G.L_pos (hHg _ hμt) hreg.1 hreg.2 (lt_trans hbp.1 hp.1.1) (lt_trans hp.1.2 hbp.2)
    have ha_eq' : a0 = a p := ha_eq
    have hb_eq' : b0 = b p := hb_eq
    have hba_pos : 0 < b p - a p := sub_pos.mpr (ha_eq' ▸ hb_eq' ▸ hab0)
    rw [← intervalIntegral.integral_neg]
    have hsub_int := intervalIntegral.integral_comp_mul_add
      (f := fun u => -(Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 u))⁻¹)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := b p - a p) (d := a p) hba_pos.ne'
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub_int
    have hsub_eq : ∫ x in a p..b p, -(Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 x))⁻¹ =
        (b p - a p) * ∫ x in (0 : ℝ)..1,
          -(Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 ((b p - a p) * x + a p)))⁻¹ := by
      rw [hsub_int, mul_inv_cancel_left₀ hba_pos.ne']
    rw [hsub_eq]
    have hsmul : (b p - a p) * ∫ x in (0 : ℝ)..1,
        -(Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 ((b p - a p) * x + a p)))⁻¹ =
        ∫ x in (0 : ℝ)..1, (b p - a p) *
          -(Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 ((b p - a p) * x + a p)))⁻¹ :=
      (intervalIntegral.integral_const_mul _ _).symm
    rw [hsmul]
    refine intervalIntegral.integral_congr_ae ?_
    have h01 : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 := by
      have hne : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [hne] with s hs hmem
      rw [uIoc_of_le zero_le_one] at hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩
    filter_upwards [h01] with s hs hmem
    have hs_oo := hs hmem
    have hs_cc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs_oo
    have hfac := hadamardH_factor hsub hD ⟨_, hHg⟩ hband hμ hp hs_cc
    have hHpos := hadamardH_pos hsub hD ⟨_, hHg⟩ hband hμ hp hs_cc
    have hs1s_pos : 0 < s * (1 - s) := mul_pos hs_oo.1 (sub_pos.mpr hs_oo.2)
    have hsqrt_T : Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 ((b p - a p) * s + a p)) =
        Real.sqrt (s * (1 - s)) * Real.sqrt (hadamardH G μ p s) := by
      rw [show (b p - a p) * s + a p = a p + (b p - a p) * s by ring, hfac, Real.sqrt_mul hs1s_pos.le]
    dsimp only [ΦX]
    rw [hsqrt_T]
    have h1 : Real.sqrt (s * (1 - s)) ≠ 0 := (Real.sqrt_pos.mpr hs1s_pos).ne'
    have h2 : Real.sqrt (hadamardH G μ p s) ≠ 0 := (Real.sqrt_pos.mpr hHpos).ne'
    have h3 : b p - a p ≠ 0 := hba_pos.ne'
    field_simp [h1, h2, h3]
  have hft_eq : ∀ p ∈ U, ft p =
      ∫ u in a p..b p,
        (G.B 1 μ u + (p.1 - Fz.B 0 (μ, p.2) u) * G.G 1 μ u / (2 * Fz.G 0 (μ, p.2) u)) /
          Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 u) := by
    intro p hp
    have hμt : (μ, p.2) ∈ paramSet K' t_big := ⟨hμ, Ioo_subset_Icc_self hp.2⟩
    have hbp := hband _ hμt
    rcases hH with ⟨_, hHg⟩
    have hreg := frozen_principalReg2 hsub hD hμ p.2
    obtain ⟨a0, b0, ha0, hab0, hb0, ha_eq, hb_eq, -, -, -, -, -, -⟩ :=
      base_data G.L_pos (hHg _ hμt) hreg.1 hreg.2 (lt_trans hbp.1 hp.1.1) (lt_trans hp.1.2 hbp.2)
    have ha_eq' : a0 = a p := ha_eq
    have hb_eq' : b0 = b p := hb_eq
    have ha0' : 0 ≤ a p := ha_eq' ▸ ha0
    have hbL : b p ≤ G.L := hb_eq' ▸ hb0
    have hba_pos : 0 < b p - a p := sub_pos.mpr (ha_eq' ▸ hb_eq' ▸ hab0)
    have hsub_int := intervalIntegral.integral_comp_mul_add
      (f := fun u => (G.B 1 μ u + (p.1 - Fz.B 0 (μ, p.2) u) * G.G 1 μ u / (2 * Fz.G 0 (μ, p.2) u)) /
        Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 u))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := b p - a p) (d := a p) hba_pos.ne'
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub_int
    have hsub_eq : ∫ x in a p..b p,
        (G.B 1 μ x + (p.1 - Fz.B 0 (μ, p.2) x) * G.G 1 μ x / (2 * Fz.G 0 (μ, p.2) x)) /
          Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 x) =
        (b p - a p) * ∫ x in (0 : ℝ)..1,
          (G.B 1 μ ((b p - a p) * x + a p) + (p.1 - Fz.B 0 (μ, p.2) ((b p - a p) * x + a p)) *
            G.G 1 μ ((b p - a p) * x + a p) / (2 * Fz.G 0 (μ, p.2) ((b p - a p) * x + a p))) /
            Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 ((b p - a p) * x + a p)) := by
      rw [hsub_int, mul_inv_cancel_left₀ hba_pos.ne']
    rw [hsub_eq]
    have hsmul : (b p - a p) * ∫ x in (0 : ℝ)..1,
        (G.B 1 μ ((b p - a p) * x + a p) + (p.1 - Fz.B 0 (μ, p.2) ((b p - a p) * x + a p)) *
          G.G 1 μ ((b p - a p) * x + a p) / (2 * Fz.G 0 (μ, p.2) ((b p - a p) * x + a p))) /
          Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 ((b p - a p) * x + a p)) =
        ∫ x in (0 : ℝ)..1, (b p - a p) *
          ((G.B 1 μ ((b p - a p) * x + a p) + (p.1 - Fz.B 0 (μ, p.2) ((b p - a p) * x + a p)) *
            G.G 1 μ ((b p - a p) * x + a p) / (2 * Fz.G 0 (μ, p.2) ((b p - a p) * x + a p))) /
            Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 ((b p - a p) * x + a p))) :=
      (intervalIntegral.integral_const_mul _ _).symm
    rw [hsmul]
    refine intervalIntegral.integral_congr_ae ?_
    have h01 : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 := by
      have hne : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [hne] with s hs hmem
      rw [uIoc_of_le zero_le_one] at hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩
    filter_upwards [h01] with s hs hmem
    have hs_oo := hs hmem
    have hs_cc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs_oo
    have hu_cc : uOf (p, s) ∈ Icc (0 : ℝ) G.L :=
      ⟨by nlinarith only [ha0', hba_pos, hs_cc.1], by nlinarith only [hbL, hba_pos, hs_cc.2]⟩
    have hG0_eq : hestenesBoth G.L (G.G 0 μ) (uOf (p, s)) = G.G 0 μ (uOf (p, s)) :=
      hestenesBoth_eq_of_mem hu_cc
    have hB0_eq : hestenesBoth G.L (G.B 0 μ) (uOf (p, s)) = G.B 0 μ (uOf (p, s)) :=
      hestenesBoth_eq_of_mem hu_cc
    have hG1_eq : hestenesBoth G.L (G.G 1 μ) (uOf (p, s)) = G.G 1 μ (uOf (p, s)) :=
      hestenesBoth_eq_of_mem hu_cc
    have hB1_eq : hestenesBoth G.L (G.B 1 μ) (uOf (p, s)) = G.B 1 μ (uOf (p, s)) :=
      hestenesBoth_eq_of_mem hu_cc
    have hfac := hadamardH_factor hsub hD ⟨_, hHg⟩ hband hμ hp hs_cc
    have hHpos := hadamardH_pos hsub hD ⟨_, hHg⟩ hband hμ hp hs_cc
    have hs1s_pos : 0 < s * (1 - s) := mul_pos hs_oo.1 (sub_pos.mpr hs_oo.2)
    have hsqrt_T : Real.sqrt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1 (uOf (p, s))) =
        Real.sqrt (s * (1 - s)) * Real.sqrt (hadamardH G μ p s) := by
      dsimp only [uOf]; rw [hfac, Real.sqrt_mul hs1s_pos.le]
    have hG_eq : GtExt (p, s) = Fz.G 0 (μ, p.2) (uOf (p, s)) := by
      dsimp only [GtExt]; rw [hG0_eq, hG1_eq, frozen_truncSM_G0]
    have hB_eq : BtExt (p, s) = Fz.B 0 (μ, p.2) (uOf (p, s)) := by
      dsimp only [BtExt]; rw [hB0_eq, hB1_eq, frozen_truncSM_B0]
    dsimp only [Φt]
    rw [hB1_eq, hG1_eq, hG_eq, hB_eq, show (b p - a p) * s + a p = uOf (p, s) by dsimp only [uOf]; ring,
      hsqrt_T]
    have h1 : Real.sqrt (s * (1 - s)) ≠ 0 := (Real.sqrt_pos.mpr hs1s_pos).ne'
    have h2 : Real.sqrt (hadamardH G μ p s) ≠ 0 := (Real.sqrt_pos.mpr hHpos).ne'
    have h3 : b p - a p ≠ 0 := hba_pos.ne'
    field_simp [h1, h2, h3]
  -- Tube around each `p₀ ∈ U`: both `hadamardH > 0` and `GtExt > 0` on `U₀ ×ˢ V₀`
  have hGt_cd : ContDiffOn ℝ 2 GtExt (U ×ˢ V) := by
    have ha2 : ContDiffOn ℝ 2 (fun q : (ℝ × ℝ) × ℝ => a q.1) (U ×ˢ V) :=
      (ha_cd.of_le (by norm_num)).comp contDiff_fst.contDiffOn fun q hq => hq.1
    have hb2 : ContDiffOn ℝ 2 (fun q : (ℝ × ℝ) × ℝ => b q.1) (U ×ˢ V) :=
      (hb_cd.of_le (by norm_num)).comp contDiff_fst.contDiffOn fun q hq => hq.1
    have hu2 : ContDiffOn ℝ 2 uOf (U ×ˢ V) := ha2.add ((hb2.sub ha2).mul contDiff_snd.contDiffOn)
    have hG0_2 : ContDiffOn ℝ 2 (fun q => hestenesBoth G.L (G.G 0 μ) (uOf q)) (U ×ˢ V) :=
      (hG0e.of_le (by norm_num)).comp hu2 huOf_maps
    have hG1_2 : ContDiffOn ℝ 2 (fun q => hestenesBoth G.L (G.G 1 μ) (uOf q)) (U ×ˢ V) :=
      (hG1e.of_le (by norm_num)).comp hu2 huOf_maps
    exact hG0_2.add ((contDiff_snd.comp contDiff_fst).contDiffOn.mul hG1_2)
  have htube : ∀ p₀ ∈ U, ∃ U₀ V₀, IsOpen U₀ ∧ IsOpen V₀ ∧ p₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      Icc (0 : ℝ) 1 ⊆ V₀ ∧ V₀ ⊆ V ∧
      ∀ q ∈ U₀ ×ˢ V₀, 0 < hadamardH G μ q.1 q.2 ∧ 0 < GtExt q := by
    intro p₀ hp₀
    have hopen1 : IsOpen {q : (ℝ × ℝ) × ℝ | q ∈ U ×ˢ V ∧ 0 < hadamardH G μ q.1 q.2} :=
      hH_cd.continuousOn.isOpen_inter_preimage (hU.prod hV) isOpen_Ioi
    have hopen2 : IsOpen {q : (ℝ × ℝ) × ℝ | q ∈ U ×ˢ V ∧ 0 < GtExt q} :=
      hGt_cd.continuousOn.isOpen_inter_preimage (hU.prod hV) isOpen_Ioi
    have hopen : IsOpen {q : (ℝ × ℝ) × ℝ | q ∈ U ×ˢ V ∧ 0 < hadamardH G μ q.1 q.2 ∧ 0 < GtExt q} := by
      convert hopen1.inter hopen2 using 1; ext q; simp [and_assoc, and_left_comm]
    have hGt_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < GtExt (p₀, s) := by
      intro s hs
      have hμt : (μ, p₀.2) ∈ paramSet K' t_big := ⟨hμ, Ioo_subset_Icc_self hp₀.2⟩
      have hbp := hband _ hμt
      rcases hH with ⟨gstar, hHg⟩
      have hreg := frozen_principalReg2 hsub hD hμ p₀.2
      obtain ⟨a0, b0, ha0, hab0, hb0, ha_eq, hb_eq, -, -, -, -, -, -⟩ :=
        base_data G.L_pos (hHg _ hμt) hreg.1 hreg.2 (lt_trans hbp.1 hp₀.1.1) (lt_trans hp₀.1.2 hbp.2)
      have ha_eq' : a0 = a p₀ := ha_eq
      have hb_eq' : b0 = b p₀ := hb_eq
      have ha0' : 0 ≤ a p₀ := ha_eq' ▸ ha0
      have hbL : b p₀ ≤ G.L := hb_eq' ▸ hb0
      have hba_pos : 0 < b p₀ - a p₀ := sub_pos.mpr (ha_eq' ▸ hb_eq' ▸ hab0)
      have hu_cc : uOf (p₀, s) ∈ Icc (0 : ℝ) G.L :=
        ⟨by nlinarith only [ha0', hba_pos, hs.1], by nlinarith only [hbL, hba_pos, hs.2]⟩
      have hG_eq : GtExt (p₀, s) = Fz.G 0 (μ, p₀.2) (uOf (p₀, s)) := by
        dsimp only [GtExt]
        rw [hestenesBoth_eq_of_mem hu_cc, hestenesBoth_eq_of_mem hu_cc, frozen_truncSM_G0]
      rw [hG_eq]
      exact lt_of_lt_of_le (hHg _ hμt).gstar_pos ((hHg _ hμt).G0_lb _ hu_cc)
    have hcov : ∀ s ∈ Icc (0 : ℝ) 1, ∃ U_s V_s, IsOpen U_s ∧ IsOpen V_s ∧
        p₀ ∈ U_s ∧ s ∈ V_s ∧
        U_s ×ˢ V_s ⊆ {q : (ℝ × ℝ) × ℝ | q ∈ U ×ˢ V ∧ 0 < hadamardH G μ q.1 q.2 ∧ 0 < GtExt q} := by
      intro s hs
      have hmem : (p₀, s) ∈ {q : (ℝ × ℝ) × ℝ | q ∈ U ×ˢ V ∧ 0 < hadamardH G μ q.1 q.2 ∧ 0 < GtExt q} :=
        ⟨⟨hp₀, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩,
          hadamardH_pos hsub hD hH hband hμ hp₀ hs, hGt_pos s hs⟩
      exact isOpen_prod_iff.mp hopen p₀ s hmem
    choose U_s V_s hUo hVo hpU hsV hsubUV using hcov
    rcases (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).elim_finite_subcover_image
        (c := fun s => if hs : s ∈ Icc (0 : ℝ) 1 then V_s s hs else ∅)
        (fun s hs => by split_ifs with h; exact hVo s hs; exact absurd hs h)
        (fun s hs => Set.mem_biUnion hs (by split_ifs with h; exact hsV s hs; exact absurd hs h)) with
      ⟨t, ht_sub, ht_fin, ht_cov⟩
    let U₀ : Set (ℝ × ℝ) := U ∩ ⋂ s ∈ t, if hs : s ∈ Icc (0 : ℝ) 1 then U_s s hs else Set.univ
    let V₀ : Set ℝ := V ∩ ⋃ s ∈ t, if hs : s ∈ Icc (0 : ℝ) 1 then V_s s hs else ∅
    have hU₀o : IsOpen U₀ := hU.inter (ht_fin.isOpen_biInter fun s _ => by split_ifs with hs; exacts [hUo s hs, isOpen_univ])
    have hV₀o : IsOpen V₀ := hV.inter (isOpen_biUnion fun s _ => by split_ifs with hs; exacts [hVo s hs, isOpen_empty])
    have hp₀U₀ : p₀ ∈ U₀ := ⟨hp₀, Set.mem_iInter₂.mpr fun s _ => by split_ifs with hs; exacts [hpU s hs, trivial]⟩
    have hIV₀ : Icc (0 : ℝ) 1 ⊆ V₀ := fun s hs =>
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ht_cov hs⟩
    refine ⟨U₀, V₀, hU₀o, hV₀o, hp₀U₀, Set.inter_subset_left, hIV₀, Set.inter_subset_left, ?_⟩
    intro q hq
    rcases Set.mem_iUnion₂.mp hq.2.2 with ⟨s, hst, hqVs⟩
    have hs : s ∈ Icc (0 : ℝ) 1 := ht_sub hst
    have hqVs' : q.2 ∈ V_s s hs := by split_ifs at hqVs; exact hqVs
    have hqUs : q.1 ∈ U_s s hs := by
      have h1 := Set.mem_iInter₂.mp hq.1.2 s hst
      split_ifs at h1; exact h1
    exact (hsubUV s hs ⟨hqUs, hqVs'⟩).2
  have hfx_cd : ContDiffOn ℝ 2 fx U := by
    intro p₀ hp₀
    rcases htube p₀ hp₀ with ⟨U₀, V₀, hU₀, hV₀, hp₀U₀, hU₀U, hIV₀, hV₀V, hpos₀⟩
    have hsub₀ : U₀ ×ˢ V₀ ⊆ U ×ˢ V := Set.prod_mono hU₀U hV₀V
    have ha2 : ContDiffOn ℝ 2 (fun q : (ℝ × ℝ) × ℝ => a q.1) (U₀ ×ˢ V₀) :=
      (ha_cd.of_le (by norm_num)).comp contDiff_fst.contDiffOn fun q hq => hU₀U hq.1
    have hb2 : ContDiffOn ℝ 2 (fun q : (ℝ × ℝ) × ℝ => b q.1) (U₀ ×ˢ V₀) :=
      (hb_cd.of_le (by norm_num)).comp contDiff_fst.contDiffOn fun q hq => hU₀U hq.1
    have hsqrt_2 : ContDiffOn ℝ 2 (fun q => Real.sqrt (hadamardH G μ q.1 q.2)) (U₀ ×ˢ V₀) := by
      intro q hq
      have hH_at := (hH_cd.mono hsub₀).contDiffAt ((hU₀.prod hV₀).mem_nhds hq)
      exact ((Real.contDiffAt_sqrt (hpos₀ q hq).1.ne').comp q hH_at).contDiffWithinAt
    have hΦX_cd : ContDiffOn ℝ 2 ΦX (U₀ ×ˢ V₀) :=
      (hb2.sub ha2).neg.div hsqrt_2 fun q hq => (Real.sqrt_pos.mpr (hpos₀ q hq).1).ne'
    have hcd₀ := contDiffOn_weighted_intervalIntegral_C2_of_prod inv_sqrt_mul_one_sub_integrable hU₀ hV₀ hIV₀ hΦX_cd
    exact ((hcd₀.contDiffAt (hU₀.mem_nhds hp₀U₀)).contDiffWithinAt : ContDiffWithinAt ℝ 2 fx U p₀)
  have hft_cd : ContDiffOn ℝ 2 ft U := by
    intro p₀ hp₀
    rcases htube p₀ hp₀ with ⟨U₀, V₀, hU₀, hV₀, hp₀U₀, hU₀U, hIV₀, hV₀V, hpos₀⟩
    have hsub₀ : U₀ ×ˢ V₀ ⊆ U ×ˢ V := Set.prod_mono hU₀U hV₀V
    have ha2 : ContDiffOn ℝ 2 (fun q : (ℝ × ℝ) × ℝ => a q.1) (U₀ ×ˢ V₀) :=
      (ha_cd.of_le (by norm_num)).comp contDiff_fst.contDiffOn fun q hq => hU₀U hq.1
    have hb2 : ContDiffOn ℝ 2 (fun q : (ℝ × ℝ) × ℝ => b q.1) (U₀ ×ˢ V₀) :=
      (hb_cd.of_le (by norm_num)).comp contDiff_fst.contDiffOn fun q hq => hU₀U hq.1
    have hu2 : ContDiffOn ℝ 2 uOf (U₀ ×ˢ V₀) := ha2.add ((hb2.sub ha2).mul contDiff_snd.contDiffOn)
    have hB0_2 : ContDiffOn ℝ 2 (fun q => hestenesBoth G.L (G.B 0 μ) (uOf q)) (U₀ ×ˢ V₀) :=
      (hB0e.of_le (by norm_num)).comp hu2 fun q hq => huOf_maps q (hsub₀ hq)
    have hB1_2 : ContDiffOn ℝ 2 (fun q => hestenesBoth G.L (G.B 1 μ) (uOf q)) (U₀ ×ˢ V₀) :=
      (hB1e.of_le (by norm_num)).comp hu2 fun q hq => huOf_maps q (hsub₀ hq)
    have hG1_2 : ContDiffOn ℝ 2 (fun q => hestenesBoth G.L (G.G 1 μ) (uOf q)) (U₀ ×ˢ V₀) :=
      (hG1e.of_le (by norm_num)).comp hu2 fun q hq => huOf_maps q (hsub₀ hq)
    have hBt_2 : ContDiffOn ℝ 2 BtExt (U₀ ×ˢ V₀) :=
      hB0_2.add ((contDiff_snd.comp contDiff_fst).contDiffOn.mul hB1_2)
    have hGt_2 : ContDiffOn ℝ 2 GtExt (U₀ ×ˢ V₀) := hGt_cd.mono hsub₀
    have hsqrt_2 : ContDiffOn ℝ 2 (fun q => Real.sqrt (hadamardH G μ q.1 q.2)) (U₀ ×ˢ V₀) := by
      intro q hq
      have hH_at := (hH_cd.mono hsub₀).contDiffAt ((hU₀.prod hV₀).mem_nhds hq)
      exact ((Real.contDiffAt_sqrt (hpos₀ q hq).1.ne').comp q hH_at).contDiffWithinAt
    have hΦt_cd : ContDiffOn ℝ 2 Φt (U₀ ×ˢ V₀) :=
      ((hb2.sub ha2).mul
        (hB1_2.add ((((contDiff_fst.comp contDiff_fst).contDiffOn.sub hBt_2).mul hG1_2).div
          (contDiffOn_const.mul hGt_2) fun q hq => (mul_pos two_pos (hpos₀ q hq).2).ne'))).div
        hsqrt_2 fun q hq => (Real.sqrt_pos.mpr (hpos₀ q hq).1).ne'
    have hcd₀ := contDiffOn_weighted_intervalIntegral_C2_of_prod inv_sqrt_mul_one_sub_integrable hU₀ hV₀ hIV₀ hΦt_cd
    exact ((hcd₀.contDiffAt (hU₀.mem_nhds hp₀U₀)).contDiffWithinAt : ContDiffWithinAt ℝ 2 ft U p₀)
  -- Combine `hfx_cd` and `hft_cd` into `ContDiffOn ℝ 3` on `U` via `hasFDerivAt_of_continuous_partials`
  have hfx_d : ∀ p ∈ U, HasDerivAt (fun x => actionS0 Fz (μ, p.2) x) (fx p) p.1 := fun p hp => by
    rw [hfx_eq p hp]
    exact actionS0_frozen_hasDerivAt_X hsub hD hH hband hμ hp
  have hft_d : ∀ p ∈ U, HasDerivAt (fun y => actionS0 Fz (μ, y) p.1) (ft p) p.2 := fun p hp => by
    rw [hft_eq p hp]
    exact actionS0_frozen_hasDerivAt_t hsub hD hH hband hμ hp
  let L : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ :=
    fun p => fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + ft p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hS0_cd_U : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => actionS0 Fz (μ, p.2) p.1) U := by
    intro p hp
    have hL_cd : ContDiffOn ℝ 2 L U := (hfx_cd.smul contDiffOn_const).add (hft_cd.smul contDiffOn_const)
    refine ((contDiffAt_succ_iff_hasFDerivAt (n := 2)).mpr
      ⟨L, ⟨U, hU.mem_nhds hp, fun q hq => hasFDerivAt_of_continuous_partials hU hfx_d hft_d hfx_cd.continuousOn hq⟩,
        hL_cd.contDiffAt (hU.mem_nhds hp)⟩).contDiffWithinAt
  exact hS0_cd_U.mono hKsub

/-- Corollary: if `t0 < t_hyp` with `HypOn` on `paramSet K' t_hyp`, `bandLo`/`bandHi` continuous on
`paramSet K' t_hyp`, and `bandLo < Jlo`, `Jhi < bandHi` on `paramSet K' t0` for compact `K'`,
then `actionS0` is jointly `C^3` on `[Jlo, Jhi] × [-t0, t0]` for every `μ ∈ K'`. -/
theorem actionS0_frozen_contDiffOn_C3_of_compact {Par : Type*} [TopologicalSpace Par]
    {G : SymbolFamily Par} {K K' : Set Par} (hK' : IsCompact K') (hsub : K' ⊆ K)
    (hD : DM G K 1) {Jlo Jhi t0 t_hyp : ℝ} (ht0 : 0 < t0) (ht_lt : t0 < t_hyp)
    (hH : HypOn (frozenFamily (truncSM G 1) 1) (paramSet K' t_hyp))
    (hcontLo : ContinuousOn (frozenFamily (truncSM G 1) 1).bandLo (paramSet K' t_hyp))
    (hcontHi : ContinuousOn (frozenFamily (truncSM G 1) 1).bandHi (paramSet K' t_hyp))
    (hband : ∀ p ∈ paramSet K' t0,
      (frozenFamily (truncSM G 1) 1).bandLo p < Jlo ∧
        Jhi < (frozenFamily (truncSM G 1) 1).bandHi p)
    {μ : Par} (hμ : μ ∈ K') :
    JetRegJ (fun X t => actionS0 (frozenFamily (truncSM G 1) 1) (μ, t) X) (Icc Jlo Jhi) t0 3 := by
  let Fz := frozenFamily (truncSM G 1) 1
  -- Positive margin `ε` on the compact set `K' × [-t0, t0]`
  have hP0_c : IsCompact (paramSet K' t0) := hK'.prod isCompact_Icc
  have hP0_ne : (paramSet K' t0).Nonempty := ⟨(μ, 0), hμ, by linarith, ht0.le⟩
  have hP0_sub : paramSet K' t0 ⊆ paramSet K' t_hyp :=
    Set.prod_mono subset_rfl (Icc_subset_Icc (by linarith) ht_lt.le)
  have hgap_c : ContinuousOn (fun p => min (Jlo - Fz.bandLo p) (Fz.bandHi p - Jhi)) (paramSet K' t_hyp) :=
    ContinuousOn.inf (continuousOn_const.sub hcontLo) (hcontHi.sub continuousOn_const)
  obtain ⟨p0, hp0, hp0_min⟩ := hP0_c.exists_isMinOn hP0_ne (hgap_c.mono hP0_sub)
  let m : ℝ := min (Jlo - Fz.bandLo p0) (Fz.bandHi p0 - Jhi)
  have hm_pos : 0 < m := lt_min (sub_pos.mpr (hband p0 hp0).1) (sub_pos.mpr (hband p0 hp0).2)
  let ε : ℝ := m / 4
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  -- Work on `{μ} ⊆ K'` so `actionS0_frozen_contDiffOn_C3` applies with a single `t_big ∈ (t0, t_hyp]`
  have hμ_sub : ({μ} : Set Par) ⊆ K' := Set.singleton_subset_iff.mpr hμ
  have hgap_t : ContinuousOn (fun t : ℝ => min (Jlo - Fz.bandLo (μ, t)) (Fz.bandHi (μ, t) - Jhi)) (Icc (-t_hyp) t_hyp) :=
    hgap_c.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hμ, ht⟩
  have hgap_ge : ∀ t ∈ Icc (-t0) t0, 2 * ε < min (Jlo - Fz.bandLo (μ, t)) (Fz.bandHi (μ, t) - Jhi) := fun t ht => by
    have h1 : m ≤ min (Jlo - Fz.bandLo (μ, t)) (Fz.bandHi (μ, t) - Jhi) := hp0_min ⟨hμ, ht⟩
    dsimp only [ε]; linarith
  have hnhds_pos : ∀ t ∈ Icc (-t0) t0, ∃ δ > 0, ∀ τ ∈ Icc (-t_hyp) t_hyp, |τ - t| < δ →
      ε < min (Jlo - Fz.bandLo (μ, τ)) (Fz.bandHi (μ, τ) - Jhi) := by
    intro t ht
    have ht_mem : t ∈ Icc (-t_hyp) t_hyp := ⟨by linarith [ht.1, ht_lt], by linarith [ht.2, ht_lt]⟩
    have h1 := Metric.continuousWithinAt_iff.mp (hgap_t t ht_mem) ε hε_pos
    rcases h1 with ⟨δ, hδ, hδ_prop⟩
    refine ⟨δ, hδ, fun τ hτ hdist => ?_⟩
    have h2 := hδ_prop hτ (by simpa only [Real.dist_eq] using hdist)
    rw [Real.dist_eq] at h2
    have h3 := (abs_lt.mp h2).1
    have h4 := hgap_ge t ht
    linarith
  obtain ⟨δ_hi, hδ_hi_pos, hδ_hi⟩ := hnhds_pos t0 ⟨by linarith, le_rfl⟩
  obtain ⟨δ_lo, hδ_lo_pos, hδ_lo⟩ := hnhds_pos (-t0) ⟨le_rfl, by linarith⟩
  set t_big : ℝ := min t_hyp (t0 + min δ_hi δ_lo / 2)
  have ht_big_gt : t0 < t_big := lt_min ht_lt (by linarith [lt_min hδ_hi_pos hδ_lo_pos])
  have ht_big_le : t_big ≤ t_hyp := min_le_left _ _
  have hH_sing : HypOn Fz (paramSet ({μ} : Set Par) t_big) := by
    obtain ⟨gstar, hHg⟩ := hH
    exact ⟨gstar, fun p hp => hHg p ⟨hμ_sub hp.1, ⟨by linarith [hp.2.1, ht_big_le], by linarith [hp.2.2, ht_big_le]⟩⟩⟩
  have hband_sing : ∀ p ∈ paramSet ({μ} : Set Par) t_big, Fz.bandLo p < Jlo - ε ∧ Jhi + ε < Fz.bandHi p := by
    rintro ⟨μ', τ⟩ ⟨hμ', hτ⟩
    have hμeq : μ' = μ := hμ'
    rw [hμeq]
    have hτ_hyp : τ ∈ Icc (-t_hyp) t_hyp := ⟨by linarith [hτ.1, ht_big_le], by linarith [hτ.2, ht_big_le]⟩
    have hgap_τ : ε < min (Jlo - Fz.bandLo (μ, τ)) (Fz.bandHi (μ, τ) - Jhi) := by
      by_cases h1 : τ ∈ Icc (-t0) t0
      · linarith [hgap_ge τ h1]
      · by_cases h2 : t0 < τ
        · exact hδ_hi τ hτ_hyp (by rw [abs_of_pos (by linarith)]; linarith [hτ.2, min_le_right t_hyp (t0 + min δ_hi δ_lo / 2), min_le_left δ_hi δ_lo])
        · have h3 : τ < -t0 := by
            by_contra hc; exact h1 ⟨by linarith, by linarith⟩
          exact hδ_lo τ hτ_hyp (by rw [abs_of_neg (by linarith)]; linarith [hτ.1, min_le_right t_hyp (t0 + min δ_hi δ_lo / 2), min_le_right δ_hi δ_lo])
    exact ⟨by linarith [lt_min_iff.mp hgap_τ |>.1], by linarith [lt_min_iff.mp hgap_τ |>.2]⟩
  exact actionS0_frozen_contDiffOn_C3 (K' := {μ}) (hμ_sub.trans hsub) hD hε_pos ht_big_gt hH_sing hband_sing rfl

end FormalResearch.JacobiEigenvectors.TheoremA

end
