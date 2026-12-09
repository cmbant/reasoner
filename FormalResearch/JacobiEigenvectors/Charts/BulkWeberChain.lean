module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCore
public import FormalResearch.JacobiEigenvectors.Charts.WeberLadder
public import FormalResearch.JacobiEigenvectors.TheoremA.SoftWeights

/-!
# Paper J, charts (P1): the bulk Weber chain skeleton (`m = 1`, `K = 0`)

Source: `charts.tex` `thm:cha-I`, `prop:cha-halfrow`, `lem:cha-weber-ladder`, `lem:cha-weber-env`.

* `weberChain`: the `LadderData` of the hard-edge Weber chart at order `m = 1`: one patch (`P = 1`, `s0 = 0`), `N_R = floor(c/h - 1/2)`,
  the Weber ladder of the coordinate `Y` (`weber_symplecticLadder`), the operator `(A, Q) = (bondA, diagQ)` of the family, the corrector row
  `(g_0, 0)` (at `m = 1`, `A^{[1]} = g_0`, `B^{[1]} = 0` exactly), `rho = rho~ = 1`, and `W, M` the Weber envelopes.  The ladder symbols
  `pp, qq` are parameters; `weberPP`, `weberQQ` are the canonical lattice-exact choice.
* `LadderData.CasLb`, `Defect0`, `Defect1`, `ABd`, `BBd` and `WeberDefectInputs`: exactly the five fields of `LadderData.Valid` that need
  the corrector analysis (`eq:eng-UC1`), stated uniformly in `(mu, X, N)`; the rest of `Valid` is proved here
  (`weberChain_valid`, with `W_mono` and `env` as inputs that `Charts/BulkWeberChainCore.lean` supplies).
* `weber_env_row`: the model-pair envelope bounds on the chain rows (`lem:cha-weber-env` (1) with the node scaling `sqrt h sqrt k2 <= B`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Finset FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Engine

/-! ### The chain -/

/-- The last row `N_R = floor(c/h - 1/2)` of the hard-edge chain (`u_{N_R} <= c < u_{N_R+1}`). -/
def weberNR (c h : ℝ) : ℤ := ⌊c / h - 1 / 2⌋

/-- **The bulk Weber chain at `m = 1`** (module docstring).  `Yf = Y(.; mu, X)` is the coordinate, `g0` the leading corrector,
`pp, qq` the ladder symbols (`P_h`, `Q_h`), evaluated only at lattice points. -/
def weberChain {Par : Type*} (F : SymbolFamily Par) (c : ℝ) (Yf g0 : ℝ → ℝ) (pp qq : ℝ → ℝ → ℝ)
    (μ : Par) (X : ℝ) (N : ℕ) : LadderData where
  P := 1
  NR := weberNR c (F.step N)
  s0 := 0
  jj := fun p => if p = 0 then 0 else weberNR c (F.step N) - 1
  A := F.bondA μ N
  Q := F.diagQ μ N X
  dd := fun _ => ddWeb
  d2 := fun _ => d2Web
  pp := fun _ => pp
  qq := fun _ => qq
  PiP := fun _ => weberPiP Yf
  PiM := fun _ => weberPiM Yf
  ω := fun _ => omegaWeb
  wf := fun _ => wWeb Yf
  AA := fun _ u _ => g0 u
  BB := fun _ _ _ => 0
  ρ := fun _ => 1
  ρt := fun _ => 1
  W := fun k => Ewell (-((k : ℝ) + 1 / 2)) |Yf (uNode (F.step N) k) / Real.sqrt (F.step N)|
  M := fun k => Mbal (-((k : ℝ) + 1 / 2)) (Yf (uNode (F.step N) k) / Real.sqrt (F.step N))

/-- The canonical `P_h`: `P_h(s) = sqrt((L - s) G_h(s))` at `h = step N`, `s >= 0` (so `P_h(s) sqrt(s) = sqrt(E)` exactly on the lattice). -/
def weberPP {Par : Type*} (F : SymbolFamily Par) (μ : Par) (N : ℕ) (s h' : ℝ) : ℝ :=
  if h' = F.step N ∧ 0 ≤ s then Real.sqrt ((F.L - s) * F.Gh μ h' s) else 0

/-- The canonical `Q_h(u) = X - B_h(u)` at `h = step N`. -/
def weberQQ {Par : Type*} (F : SymbolFamily Par) (μ : Par) (N : ℕ) (X u h' : ℝ) : ℝ :=
  if h' = F.step N then X - F.Bh μ h' u else 0

/-! ### Lattice facts -/

lemma weberNR_spec (c h : ℝ) :
    ((weberNR c h : ℤ) : ℝ) + 1 / 2 ≤ c / h ∧ c / h < ((weberNR c h : ℤ) : ℝ) + 3 / 2 := by
  have h1 := Int.floor_le (c / h - 1 / 2)
  have h2 := Int.lt_floor_add_one (c / h - 1 / 2)
  unfold weberNR
  constructor <;> linarith

lemma uNode_weberNR_le {c h : ℝ} (hh : 0 < h) : uNode h (weberNR c h) ≤ c := by
  have := (weberNR_spec c h).1
  unfold uNode
  rw [le_div_iff₀ hh] at this
  exact this

lemma lt_uNode_weberNR_succ {c h : ℝ} (hh : 0 < h) : c < uNode h (weberNR c h + 1) := by
  have := (weberNR_spec c h).2
  unfold uNode
  rw [div_lt_iff₀ hh] at this
  push_cast
  linarith

lemma two_le_weberNR {c h : ℝ} (hh : 0 < h) (hc : 5 / 2 * h ≤ c) : 2 ≤ weberNR c h := by
  have : (2 : ℝ) ≤ c / h - 1 / 2 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hh]; linarith
  exact Int.le_floor.mpr (by exact_mod_cast this)

lemma weberNR_lt {c σ h L : ℝ} {N : ℕ} (hh : 0 < h) (hL : L = ((N : ℝ) + 1) * h) (hcs : c + σ < L) (hσ : h ≤ σ) :
    weberNR c h < (N : ℤ) := by
  have h1 := (weberNR_spec c h).1
  rw [le_div_iff₀ hh] at h1
  have h2 : ((weberNR c h : ℤ) : ℝ) < (N : ℝ) := by nlinarith
  exact_mod_cast h2

/-- The canonical `pp` is lattice-exact: `P_h(s_k) sqrt(s_k) = a_k` for `-1 <= k <= N_R` (`N_R < N`). -/
lemma weberPP_lattice {Par : Type*} (F : SymbolFamily Par) (μ : Par) (N : ℕ) {k : ℤ} (hk : -1 ≤ k) (hkN : k < (N : ℤ)) :
    weberPP F μ N (((k : ℝ) + 1) * F.step N) (F.step N) * Real.sqrt (((k : ℝ) + 1) * F.step N) = F.bondA μ N k := by
  have hh' : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (-1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hc : F.step N = F.step N ∧ 0 ≤ ((k : ℝ) + 1) * F.step N := ⟨rfl, by positivity⟩
  simp only [weberPP, hc, and_self, ↓reduceIte]
  rcases hk.eq_or_lt with rfl | hk0
  · simp [SymbolFamily.bondA]
  · have hk0' : 0 ≤ k := by omega
    unfold SymbolFamily.bondA SymbolFamily.entryE sNode
    simp only [hk0', hkN, and_self, ↓reduceIte]
    have e : Real.sqrt ((F.L - ((k : ℝ) + 1) * F.step N) * F.Gh μ (F.step N) (((k : ℝ) + 1) * F.step N)) *
        Real.sqrt (((k : ℝ) + 1) * F.step N) =
        Real.sqrt ((((k : ℝ) + 1) * F.step N) * ((F.L - ((k : ℝ) + 1) * F.step N) *
          F.Gh μ (F.step N) (((k : ℝ) + 1) * F.step N))) := by
      rw [mul_comm, ← Real.sqrt_mul (by positivity)]
    rw [e]
    congr 1
    ring

lemma weberQQ_lattice {Par : Type*} (F : SymbolFamily Par) (μ : Par) (N : ℕ) (X : ℝ) (k : ℤ) :
    weberQQ F μ N X (((k : ℝ) + 1 / 2) * F.step N) (F.step N) = F.diagQ μ N X k := by
  simp [weberQQ, SymbolFamily.diagQ, SymbolFamily.entryB, uNode]

/-! ### The defect inputs -/

namespace LadderData

variable (D : LadderData)

/-- (S1) via `eq:eng-UC1`: the Casoratian lower bound, in the form of `PreValid.cas_lb`. -/
def CasLb (cm h : ℝ) : Prop :=
  ∀ p ∈ Icc 1 D.P, ∀ k ∈ Icc (max (D.jj (p - 1)) 0) (D.jj p + 1),
    cm ≤ |Fcas (D.pp p) (D.AA p) (D.BB p) (D.PiM p) (((k : ℝ) + 1 / 2) * h + h / 2) h|

/-- (R) component 0 of `eq:eng-UC1`, in the form of `PreValid.defect0`. -/
def Defect0 (KD h : ℝ) (m : ℕ) : Prop :=
  ∀ p ∈ Icc 1 D.P, ∀ k ∈ Icc (eqLo D.s0 D.jj p) (D.jj p),
    |defectRow (D.pp p) (D.qq p) (D.AA p) (D.BB p) (D.PiP p) (D.PiM p) (((k : ℝ) + 1 / 2) * h) h 0|
      ≤ KD * h ^ (m + 1) * D.ρ k

/-- (R) component 1 of `eq:eng-UC1`, in the form of `PreValid.defect1`. -/
def Defect1 (KD h : ℝ) (m : ℕ) : Prop :=
  ∀ p ∈ Icc 1 D.P, ∀ k ∈ Icc (eqLo D.s0 D.jj p) (D.jj p),
    |defectRow (D.pp p) (D.qq p) (D.AA p) (D.BB p) (D.PiP p) (D.PiM p) (((k : ℝ) + 1 / 2) * h) h 1|
      ≤ KD * h ^ (m + 1) * D.ρt k

/-- (S2) `|A| <= K_A`, in the form of `PreValid.A_bd`. -/
def ABd (KA h : ℝ) : Prop :=
  ∀ p ∈ Icc 1 D.P, ∀ k ∈ Icc (max (D.jj (p - 1)) 0) (D.jj p + 1), |D.AA p (((k : ℝ) + 1 / 2) * h) h| ≤ KA

/-- (S2) `|h B rho/rho~| <= K_B`, in the form of `PreValid.B_bd`. -/
def BBd (KB h : ℝ) : Prop :=
  ∀ p ∈ Icc 1 D.P, ∀ k ∈ Icc (max (D.jj (p - 1)) 0) (D.jj p + 1),
    |h * D.BB p (((k : ℝ) + 1 / 2) * h) h| * (D.ρ k / D.ρt k) ≤ KB

/-- (S2) envelopes of the model pairs, in the form of `PreValid.env`. -/
def EnvRows (Kw h : ℝ) : Prop :=
  ∀ p ∈ Icc 1 D.P, ∀ k ∈ Icc (max (D.jj (p - 1)) 0) (D.jj p + 1),
    |D.wf p 0 (((k : ℝ) + 1 / 2) * h) h 0| ≤ Kw * D.W k * D.M k ∧
    |D.wf p 1 (((k : ℝ) + 1 / 2) * h) h 0| ≤ Kw * (D.W k)⁻¹ * D.M k ∧
    D.ρt k * |D.wf p 0 (((k : ℝ) + 1 / 2) * h) h 1| ≤ Kw * D.ρ k * D.W k * D.M k ∧
    D.ρt k * |D.wf p 1 (((k : ℝ) + 1 / 2) * h) h 1| ≤ Kw * D.ρ k * (D.W k)⁻¹ * D.M k

end LadderData

/-- **The defect inputs of the bulk Weber chain**: exactly the five fields of `LadderData.Valid` that need the corrector analysis
(`thm:eng-corr`, `prop:cha-halfrow`, `eq:eng-UC1`): `cas_lb`, `defect0`, `defect1`, `A_bd`, `B_bd` for the chain `chain mu X N`, uniformly
in `mu in P`, `X in [Jlo, Jhi]`, `N >= N1`, with the order-`m` defect `K_D h^{m+1}`.  Discharged in package P4. -/
structure WeberDefectInputs {Par : Type*} (P : Set Par) (Jlo Jhi : ℝ) (step : ℕ → ℝ) (chain : Par → ℝ → ℕ → LadderData)
    (cm KD KA KB : ℝ) (m N1 : ℕ) : Prop where
  cas_lb : ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, N1 ≤ N → (chain μ X N).CasLb cm (step N)
  defect0 : ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, N1 ≤ N → (chain μ X N).Defect0 KD (step N) m
  defect1 : ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, N1 ≤ N → (chain μ X N).Defect1 KD (step N) m
  A_bd : ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, N1 ≤ N → (chain μ X N).ABd KA (step N)
  B_bd : ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, N1 ≤ N → (chain μ X N).BBd KB (step N)

lemma WeberDefectInputs.mono {Par : Type*} {P : Set Par} {Jlo Jhi : ℝ} {step : ℕ → ℝ} {chain : Par → ℝ → ℕ → LadderData}
    {cm KD KA KB : ℝ} {m N1 N2 : ℕ} (h : WeberDefectInputs P Jlo Jhi step chain cm KD KA KB m N1) (h12 : N1 ≤ N2) :
    WeberDefectInputs P Jlo Jhi step chain cm KD KA KB m N2 :=
  ⟨fun μ hμ X hX N hN => h.cas_lb μ hμ X hX N (h12.trans hN), fun μ hμ X hX N hN => h.defect0 μ hμ X hX N (h12.trans hN),
    fun μ hμ X hX N hN => h.defect1 μ hμ X hX N (h12.trans hN), fun μ hμ X hX N hN => h.A_bd μ hμ X hX N (h12.trans hN),
    fun μ hμ X hX N hN => h.B_bd μ hμ X hX N (h12.trans hN)⟩

/-! ### Envelope bounds on the rows -/

lemma wWeb_zero_apply (Yf : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    wWeb Yf 0 (x * h) h = ![ut pcU (-x) (Yf (x * h) / Real.sqrt h),
      Real.sqrt h * deriv (ut pcU (-x)) (Yf (x * h) / Real.sqrt h)] := by
  simp only [wWeb, hh.not_ge, ↓reduceIte, mul_div_cancel_right₀ _ hh.ne']

lemma wWeb_one_apply (Yf : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    wWeb Yf 1 (x * h) h = ![vt pcV (-x) (Yf (x * h) / Real.sqrt h),
      Real.sqrt h * deriv (vt pcV (-x)) (Yf (x * h) / Real.sqrt h)] := by
  simp only [wWeb, hh.not_ge, ↓reduceIte, mul_div_cancel_right₀ _ hh.ne']

lemma mul_abs_le_of_rpow {κ s B T d : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) (hB : s * Real.sqrt κ ≤ B)
    (h : κ ^ (-(1 : ℝ) / 2) * |d| ≤ T) : s * |d| ≤ B * T := by
  have hsq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have e : κ ^ (-(1 : ℝ) / 2) = (Real.sqrt κ)⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2) by norm_num, Real.rpow_neg hκ.le, ← Real.sqrt_eq_rpow]
  rw [e] at h
  have hT : 0 ≤ T := le_trans (by positivity) h
  calc s * |d| = (s * Real.sqrt κ) * ((Real.sqrt κ)⁻¹ * |d|) := by field_simp
    _ ≤ B * T := mul_le_mul hB h (by positivity) (le_trans (by positivity) hB)

/-- **Envelope bounds on a chain row** (`lem:cha-weber-env` (1), node scaling): for `0 < h <= L`, `(j + 1/2) h <= c`, `|Y| <= C_Y`,
the four components of the Weber pair at `a = -(j+1/2)`, `Z = Y/sqrt h` are bounded by `K_w E_well^{+-1} M_bal`
(the derivative components after the factor `sqrt h`). -/
def WeberEnvRowBound (Kw c CY L : ℝ) : Prop :=
  ∀ (h Yv : ℝ) (j : ℕ), 0 < h → h ≤ L → ((j : ℝ) + 1 / 2) * h ≤ c → |Yv| ≤ CY →
      |ut pcU (-((j : ℝ) + 1 / 2)) (Yv / Real.sqrt h)| ≤
          Kw * Ewell (-((j : ℝ) + 1 / 2)) |Yv / Real.sqrt h| * Mbal (-((j : ℝ) + 1 / 2)) (Yv / Real.sqrt h) ∧
      |vt pcV (-((j : ℝ) + 1 / 2)) (Yv / Real.sqrt h)| ≤
          Kw * (Ewell (-((j : ℝ) + 1 / 2)) |Yv / Real.sqrt h|)⁻¹ * Mbal (-((j : ℝ) + 1 / 2)) (Yv / Real.sqrt h) ∧
      Real.sqrt h * |deriv (ut pcU (-((j : ℝ) + 1 / 2))) (Yv / Real.sqrt h)| ≤
          Kw * Ewell (-((j : ℝ) + 1 / 2)) |Yv / Real.sqrt h| * Mbal (-((j : ℝ) + 1 / 2)) (Yv / Real.sqrt h) ∧
      Real.sqrt h * |deriv (vt pcV (-((j : ℝ) + 1 / 2))) (Yv / Real.sqrt h)| ≤
          Kw * (Ewell (-((j : ℝ) + 1 / 2)) |Yv / Real.sqrt h|)⁻¹ * Mbal (-((j : ℝ) + 1 / 2)) (Yv / Real.sqrt h)

lemma weber_env_row (c CY L : ℝ) :
    ∃ Kw : ℝ, 0 < Kw ∧ WeberEnvRowBound Kw c CY L := by
  obtain ⟨CW, hCW, henv⟩ := weber_env_well
  set B : ℝ := 1 + Real.sqrt L + |CY| + Real.sqrt (2 * c) with hB
  have hB1 : 1 ≤ B := by
    have := Real.sqrt_nonneg L; have := Real.sqrt_nonneg (2 * c); have := abs_nonneg CY; linarith
  refine ⟨2 * CW * B, by have := hB1; positivity, ?_⟩
  intro h Yv j hh hhL hjc hY
  obtain ⟨he1, he2⟩ := henv j (Yv / Real.sqrt h)
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  set z := Yv / Real.sqrt h with hz
  set a : ℝ := -((j : ℝ) + 1 / 2) with ha
  have hE := Ewell_pos a |z|
  have hM : 0 < Mbal a z := Real.rpow_pos_of_pos (k2_pos _ _) _
  have hκ : 0 < k2 a z := k2_pos _ _
  -- the node factor `sqrt h * sqrt k2 <= B`
  have hnode : Real.sqrt h * Real.sqrt (k2 a z) ≤ B := by
    have hk := weber_k2_le j z
    have h1 : Real.sqrt (k2 a z) ≤ 1 + |z| + Real.sqrt (2 * ((j : ℝ) + 1 / 2)) := by
      calc Real.sqrt (k2 a z) ≤ Real.sqrt ((1 + |z| + Real.sqrt (2 * ((j : ℝ) + 1 / 2))) ^ 2) := Real.sqrt_le_sqrt hk
        _ = _ := Real.sqrt_sq (by positivity)
    have h2 : Real.sqrt h * |z| = |Yv| := by
      rw [hz, abs_div, abs_of_pos hs]; field_simp
    have h3 : Real.sqrt h * Real.sqrt (2 * ((j : ℝ) + 1 / 2)) ≤ Real.sqrt (2 * c) := by
      rw [← Real.sqrt_mul hh.le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h4 : Real.sqrt h ≤ Real.sqrt L := Real.sqrt_le_sqrt hhL
    calc Real.sqrt h * Real.sqrt (k2 a z) ≤ Real.sqrt h * (1 + |z| + Real.sqrt (2 * ((j : ℝ) + 1 / 2))) :=
          mul_le_mul_of_nonneg_left h1 hs.le
      _ = Real.sqrt h + Real.sqrt h * |z| + Real.sqrt h * Real.sqrt (2 * ((j : ℝ) + 1 / 2)) := by ring
      _ ≤ B := by rw [h2, hB]; linarith [le_abs_self CY]
  have hEM : 0 ≤ Ewell a |z| * Mbal a z := by positivity
  have hEM' : 0 ≤ (Ewell a |z|)⁻¹ * Mbal a z := by positivity
  have c1 : 0 ≤ |ut pcU a z| := abs_nonneg _
  have c2 : 0 ≤ (k2 a z) ^ (-(1 : ℝ) / 2) * |deriv (ut pcU a) z| := by positivity
  have d1 : 0 ≤ |vt pcV a z| := abs_nonneg _
  have d2 : 0 ≤ (k2 a z) ^ (-(1 : ℝ) / 2) * |deriv (vt pcV a) z| := by positivity
  have hKB : 2 * CW ≤ 2 * CW * B := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc |ut pcU a z| ≤ 2 * CW * Ewell a |z| * Mbal a z := by linarith
      _ ≤ 2 * CW * B * Ewell a |z| * Mbal a z := by
          have := mul_le_mul_of_nonneg_right hKB hEM
          nlinarith
  · calc |vt pcV a z| ≤ 2 * CW * (Ewell a |z|)⁻¹ * Mbal a z := by linarith
      _ ≤ 2 * CW * B * (Ewell a |z|)⁻¹ * Mbal a z := by
          have := mul_le_mul_of_nonneg_right hKB hEM'
          nlinarith
  · have := mul_abs_le_of_rpow hκ hs.le hnode (d := deriv (ut pcU a) z) (T := 2 * CW * Ewell a |z| * Mbal a z) (by linarith)
    calc _ ≤ _ := this
      _ = _ := by ring
  · have := mul_abs_le_of_rpow hκ hs.le hnode (d := deriv (vt pcV a) z) (T := 2 * CW * (Ewell a |z|)⁻¹ * Mbal a z) (by linarith)
    calc _ ≤ _ := this
      _ = _ := by ring


/-- The window `Icc (max (jj 0) 0) (jj 1 + 1)` of the chain is `Icc 0 N_R`. -/
lemma weberChain_window {Par : Type*} (F : SymbolFamily Par) (c : ℝ) (Yf g0 : ℝ → ℝ) (pp qq : ℝ → ℝ → ℝ) (μ : Par) (X : ℝ) (N : ℕ) :
    Icc (max ((weberChain F c Yf g0 pp qq μ X N).jj (1 - 1)) 0) ((weberChain F c Yf g0 pp qq μ X N).jj 1 + 1) =
      Icc (0 : ℤ) (weberNR c (F.step N)) := by
  simp [weberChain]

/-- **`env` for the chain** (`lem:cha-weber-env` (1)): from `weber_env_row` and the node bounds `u_k <= c`, `|Y(u_k)| <= C_Y`. -/
lemma weberChain_envRows {Par : Type*} (F : SymbolFamily Par) (c CY Kw : ℝ) (Yf g0 : ℝ → ℝ) (pp qq : ℝ → ℝ → ℝ) (μ : Par) (X : ℝ) (N : ℕ)
    (hrow : WeberEnvRowBound Kw c CY F.L)
    (hY : ∀ k ∈ Icc (0 : ℤ) (weberNR c (F.step N)), |Yf (uNode (F.step N) k)| ≤ CY) :
    (weberChain F c Yf g0 pp qq μ X N).EnvRows Kw (F.step N) := by
  have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hhL : F.step N ≤ F.L := by
    unfold SymbolFamily.step FormalResearch.JB.stepSize
    rw [div_le_iff₀ (by positivity)]; nlinarith [F.L_pos, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  intro p hp k hk
  have hp1 : p = 1 := by
    have := Finset.mem_Icc.mp hp
    have hP : (weberChain F c Yf g0 pp qq μ X N).P = 1 := rfl
    omega
  subst hp1
  rw [weberChain_window] at hk
  obtain ⟨hk0, hkN⟩ := Finset.mem_Icc.mp hk
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  have hjc : ((j : ℝ) + 1 / 2) * F.step N ≤ c := by
    have h1 := uNode_weberNR_le (c := c) hh
    have h2 : (j : ℝ) ≤ ((weberNR c (F.step N) : ℤ) : ℝ) := by exact_mod_cast hkN
    unfold uNode at h1
    nlinarith
  have hYj := hY (j : ℤ) hk
  have e1 := wWeb_zero_apply Yf hh ((j : ℝ) + 1 / 2)
  have e2 := wWeb_one_apply Yf hh ((j : ℝ) + 1 / 2)
  obtain ⟨b1, b2, b3, b4⟩ := hrow _ _ j hh hhL hjc hYj
  have hu : uNode (F.step N) (j : ℤ) = ((j : ℝ) + 1 / 2) * F.step N := by simp [uNode]
  simp only [Int.cast_natCast, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one, weberChain, hu] at *
  simp only [one_mul, mul_one, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact ⟨b1, b2, b3, b4⟩


/-- **`LadderData.Valid` for the bulk Weber chain at `m = 1`**, modulo the five defect fields (`CasLb`, `Defect0`, `Defect1`, `ABd`, `BBd`),
the monotonicity `W_mono` and the envelope rows `EnvRows` (supplied in `Charts/BulkWeberChainCore.lean`).  Everything else (`ladder`,
`annih`, `A_hard`, `D_hard`, `A_eq`, `Q_eq`, `M_pos`, `W_pos`, bookkeeping, `transfer`) is proved here (`lem:cha-weber-ladder`). -/
theorem weberChain_valid {Par : Type*} (F : SymbolFamily Par) (c : ℝ) (Yf g0 : ℝ → ℝ) (pp qq : ℝ → ℝ → ℝ) (μ : Par) (X : ℝ) (N : ℕ)
    (cs : ChainConsts) (hNR : 2 ≤ weberNR c (F.step N))
    (hpp : ∀ k ∈ Icc (-1 : ℤ) (weberNR c (F.step N)),
      pp (((k : ℝ) + 1) * F.step N) (F.step N) * Real.sqrt (((k : ℝ) + 1) * F.step N) = F.bondA μ N k)
    (hqq : ∀ k ∈ Icc (0 : ℤ) (weberNR c (F.step N)), qq (((k : ℝ) + 1 / 2) * F.step N) (F.step N) = F.diagQ μ N X k)
    (hmono : ∀ k ∈ Icc (0 : ℤ) (weberNR c (F.step N)), ∀ j ∈ Icc (0 : ℤ) (weberNR c (F.step N)), k ≤ j →
      (weberChain F c Yf g0 pp qq μ X N).W k ≤ cs.CE * (weberChain F c Yf g0 pp qq μ X N).W j)
    (henv : (weberChain F c Yf g0 pp qq μ X N).EnvRows cs.Kw (F.step N))
    (hcas : (weberChain F c Yf g0 pp qq μ X N).CasLb cs.cm (F.step N))
    (hd0 : (weberChain F c Yf g0 pp qq μ X N).Defect0 cs.KD (F.step N) 1)
    (hd1 : (weberChain F c Yf g0 pp qq μ X N).Defect1 cs.KD (F.step N) 1)
    (hA : (weberChain F c Yf g0 pp qq μ X N).ABd cs.KA (F.step N))
    (hB : (weberChain F c Yf g0 pp qq μ X N).BBd cs.KB (F.step N)) :
    (weberChain F c Yf g0 pp qq μ X N).Valid cs (F.step N) 1 := by
  have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hP : (weberChain F c Yf g0 pp qq μ X N).P = 1 := rfl
  refine
    { h_pos := hh
      P_pos := le_refl _
      jj0 := by simp [weberChain]
      jj_mono := fun p hp => by
        have : p = 0 := by rw [hP] at hp; omega
        subst this
        simp [weberChain]; omega
      jj_last := by simp [weberChain]
      s0_cases := Or.inl rfl
      ladder := fun p _ => weber_symplecticLadder Yf
      omega_eq := fun p _ => rfl
      A_eq := fun p _ k hk => ?_
      Q_eq := fun p _ k hk => ?_
      A_hard := fun _ => by simp [weberChain, SymbolFamily.bondA]
      D_hard := fun _ => ?_
      annih := fun _ => ?_
      M_pos := fun j _ => Real.rpow_pos_of_pos (k2_pos _ _) _
      W_pos := fun j _ => Ewell_pos _ _
      W_mono := hmono
      ρ_nonneg := fun _ => zero_le_one
      ρt_pos := fun _ _ => one_pos
      cas_lb := hcas
      defect0 := hd0
      defect1 := hd1
      A_bd := hA
      B_bd := hB
      env := henv
      transfer := fun p h1 h2 => by rw [hP] at h2; omega }
  · have e : ((k : ℝ) + 1 / 2) * F.step N + F.step N / 2 = ((k : ℝ) + 1) * F.step N := by ring
    simp only [ladderA, bondUp, Dp, ddWeb, weberChain, e]
    exact hpp k hk
  · exact hqq k hk
  · simp only [Dm, ddWeb, weberChain]
    rw [show 1 / 2 * F.step N - F.step N / 2 = 0 by ring, Real.sqrt_zero]
  · have := weber_annih Yf hh
    rw [show ((0 : ℝ) + 1 / 2) * F.step N = 1 / 2 * F.step N by ring] at this
    exact this

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weberChain_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weberChain_valid

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weber_env_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weber_env_row

end FormalResearch.JacobiEigenvectors.Charts
