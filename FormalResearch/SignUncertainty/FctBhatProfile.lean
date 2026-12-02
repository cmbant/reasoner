/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctBhatSymbol
public import FormalResearch.SignUncertainty.FctBumpDecomp
public import FormalResearch.SignUncertainty.FctCeMidPos

/-!
# The second floor-trimming bump `B_ĥ` of `(fct:Bh-def)`, four-piece decomposition, and `ReflBumpProfileHyp`

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, eq. `(fct:Bh-def)` (Section 5),
Lemma FCT.7b (`fct:bump-sym-check`) (c) fourth bullet, and Proposition FCT.8 (`fct:ce-band`).

The second floor-trimming bump of the Cohn--Elkies pair `(fct:Wce-negh)`--`(fct:Wce-hhat)` is
```
B_ĥ(L) = χ(L / (3 δ_L)) [ γ(L̃) ((1 + η(L)) I_osc^{ĥ,D^{CE}}(L̃) − (1 − η(L)) I_fl^{ĥ}(L̃)) + K₃ c⁻¹ I_fl(L) ]
```
with `δ_L = physDelta c`, `L̃ = L − θ₁^- / c = L − physShift (-1) c`, `γ = physGamma`, `η = physEta`,
`I_osc^{ĥ,D^{CE}} = hhatIoscD h c`, `I_fl^{ĥ} = uctIflHhat`, `I_fl = uctIfl`.

* `hhatBump`: generic definition of `(fct:Bh-def)` abstract over `(O, F, Fl)`.
* `hhatBump_pieces`: generic four-piece `SymW` decomposition (reusing `physBump_pieces` for the
  difference and the two `η`-margin pieces, plus `χ(L/3δ) K₃ c⁻¹ Fl(L)`).
* `hhatBump_profile`: generic `BumpProfile (3/2) δ M (5/2) (3/2) K` bound for `hhatBump`.
* `ceHhatBump`: concrete definition of `B_ĥ` matching `(fct:Bh-def)`.
* `ceHhatBump_decomp`: concrete four-piece `SymW` / `BSym` / `BumpProfile` decomposition of
  `ceHhatBump χ h K1 K3 c` with constants and `c`-threshold independent of `K1, K3, c`.
* `ceHhatBump_reflBumpProfileHyp`: proves `ReflBumpProfileHyp (ceHhatBump χ h K1 K3)` for every
  `K₄ ≥ 1`, `h : FctWarpSolveStmtK .ce K4`, and `K₁, K₃ ∈ ℝ` (discharging the `ReflBumpProfileHyp`
  hypothesis of `fct_ce_negh_mid_pos`).
* `ceHhatBump_stripAdmissFull`: `StripAdmissFullData (1/2)` for `bumpDW c (ceHhatBump ... c)` and
  its reflection.
* `fct_ce_negh_mid_pos_concrete_bhat`: instantiation of `fct_ce_negh_mid_pos` with `ceHhatBump`.

Class: proved, no open hypotheses.
-/

@[expose] public section

open Set Finset Filter Topology
open scoped ContDiff Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctSym.SymW FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-! ### 1. Generic `hhatBump` and its four-piece symbol decomposition -/

/-- Generic `(fct:Bh-def)` bump profile as a function of `L`:
`χ(L / (3 δ)) * (γ(L̃) * ((1 + η(L)) O(L) − (1 − η(L)) F(L)) + K₃ c⁻¹ Fl(L))`. -/
noncomputable def hhatBump (χ : ℝ → ℝ) (c δ s K1 K3 : ℝ) (O F Fl : ℝ → ℝ) (x : ℝ) : ℝ :=
  χ (x / (3 * δ)) *
    (physGamma c s x * ((1 + physEta c K1 x) * O x - (1 - physEta c K1 x) * F x) +
      K3 * c⁻¹ * Fl x)

/-- Symbol constants for the fourth piece `χ(L/3δ) K₃ c⁻¹ Fl(L)` of `B_ĥ`. -/
noncomputable def KpHhatFl (Kχ KFl : ℕ → ℝ) : ℕ → ℝ := Kmul Kχ KFl

/-- Total symbol constants of `hhatBump` (sum of the four pieces). -/
noncomputable def KpHhatTot (Kχ KΦ KR KFl : ℕ → ℝ) (r : ℕ) : ℝ :=
  KpDiff Kχ KΦ KR r + KpMar1 Kχ KΦ KR r + KpMar2 Kχ KΦ KR r + KpHhatFl Kχ KFl r

/-- **Lemma FCT.7b (c), fourth bullet (generic)**: the four pieces of `hhatBump` obey `SymW` on
`[3δ/2, ∞)` with explicit constants independent of `c, δ, s, K₁, K₃`:
1. `χ γ (O − F) ∈ (M_Φ M_R, α_Φ − 1, β_Φ)`;
2. `χ γ K₁ c⁻² L⁻² (O + F) ∈ (|K₁ c⁻²| M_Φ (M_R + 2), α_Φ + 2, β_Φ + 2)`;
3. `χ γ K₁ c⁻¹ (O + F) ∈ (|K₁ c⁻¹| M_Φ (M_R + 2), α_Φ, β_Φ)`;
4. `χ K₃ c⁻¹ Fl ∈ (|K₃ c⁻¹| M_Fl, α_Fl, β_Fl)`. -/
theorem hhatBump_pieces {χ : ℝ → ℝ} (hχ : IsCutoff χ) {Kχ : ℕ → ℝ}
    (hKχ : ∀ (r : ℕ) (s : ℝ), |iteratedDeriv r χ s| ≤ Kχ r)
    {KΦ KR KFl : ℕ → ℝ} {c δ s K1 K3 MΦ αΦ βΦ MR MFl αFl βFl : ℝ} {F R Fl : ℝ → ℝ}
    (hδ : 0 < δ) (hs : |s| ≤ 3 / 2 * δ / 2)
    (hsmall : (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * (3 / 2 * δ) ^ (-3 : ℝ) ≤ 1)
    (hMR : 0 ≤ MR)
    (hF : SymW (Ici (3 / 2 * δ)) (pw MΦ αΦ βΦ) KΦ F)
    (hR : SymW (Ici (3 / 2 * δ)) (pw MR (-1) 0) KR (fun x => R x - 1))
    (hFl : SymW (Ici (3 / 2 * δ)) (pw MFl αFl βFl) KFl Fl) :
    SymW (Ici (3 / 2 * δ)) (pw (MΦ * MR) (αΦ - 1) βΦ) (KpDiff Kχ KΦ KR)
        (fun x => χ (x / (3 * δ)) * physGamma c s x * (F x * R x - F x)) ∧
      SymW (Ici (3 / 2 * δ)) (pw (|K1 * c⁻¹ ^ 2| * (MΦ * (MR + 2))) (αΦ + 2) (βΦ + 2)) (KpMar1 Kχ KΦ KR)
        (fun x => χ (x / (3 * δ)) * physGamma c s x * (K1 * c⁻¹ ^ 2 * x ^ (-2 : ℝ) * (F x * R x + F x))) ∧
      SymW (Ici (3 / 2 * δ)) (pw (|K1 * c⁻¹| * (MΦ * (MR + 2))) αΦ βΦ) (KpMar2 Kχ KΦ KR)
        (fun x => χ (x / (3 * δ)) * physGamma c s x * (K1 * c⁻¹ * (F x * R x + F x))) ∧
      SymW (Ici (3 / 2 * δ)) (pw (|K3 * c⁻¹| * MFl) αFl βFl) (KpHhatFl Kχ KFl)
        (fun x => χ (x / (3 * δ)) * (K3 * c⁻¹ * Fl x)) := by
  have hx0 : 0 < 3 / 2 * δ := by positivity
  have hxpos : ∀ x ∈ Ici (3 / 2 * δ), 0 < x := fun x hx => lt_of_lt_of_le hx0 hx
  have hT0 : SymW (Set.Icc (3 / 2 * δ) (6 * δ)) (pw 0 (-(1 / 2)) (3 / 2)) Kone (fun _ => (0 : ℝ)) :=
    (SymW.const (S := Set.Icc (3 / 2 * δ) (6 * δ)) (fun x hx => lt_of_lt_of_le hx0 hx.1) 0).of_le
      (fun x _ => by simp [pw]) (fun _ => le_rfl)
  obtain ⟨p1, p2, p3, _⟩ := physBump_pieces hχ hKχ (c := c) (δ := δ) (s := s) (K1 := K1) (K4 := 0)
    (MΦ := MΦ) (αΦ := αΦ) (βΦ := βΦ) (MR := MR) (MT := 0) hδ hs hsmall hMR le_rfl hF hR hT0
  have hχ3 : SymW (Ici (3 / 2 * δ)) (fun _ => 1) Kχ (fun x => χ (x / (3 * δ))) :=
    hχ.symW hKχ (by positivity) hxpos
  have hp4_raw := hχ3.mul (hFl.smul (K3 * c⁻¹))
  have hp4 : SymW (Ici (3 / 2 * δ)) (pw (|K3 * c⁻¹| * MFl) αFl βFl) (KpHhatFl Kχ KFl)
      (fun x => χ (x / (3 * δ)) * (K3 * c⁻¹ * Fl x)) :=
    hp4_raw.of_le (fun x _ => by
      show 1 * (|K3 * c⁻¹| * pw MFl αFl βFl x) ≤ pw (|K3 * c⁻¹| * MFl) αFl βFl x
      rw [one_mul, pw_scale]) (fun _ => le_rfl)
  exact ⟨p1, p2, p3, hp4⟩

/-- **Generic `BumpProfile` for `hhatBump`**: for `F ∈ (M_Φ, 1/2, 3/2)`, `R − 1 ∈ (M_R, -1, 0)`,
`Fl ∈ (M_Fl, 3/2, 3/2)`, `hhatBump` is a `BumpProfile (3/2) δ M_tot (5/2) (3/2) K_tot` with
`K_tot = KpHhatTot` independent of `c, δ, s, K₁, K₃`. -/
theorem hhatBump_profile {χ : ℝ → ℝ} (hχ : IsCutoff χ) {Kχ : ℕ → ℝ}
    (hKχ : ∀ (r : ℕ) (s : ℝ), |iteratedDeriv r χ s| ≤ Kχ r)
    {KΦ KR KFl : ℕ → ℝ} {c δ s K1 K3 MΦ MR MFl : ℝ} {F R Fl : ℝ → ℝ}
    (hδ : 0 < δ) (hs : |s| ≤ 3 / 2 * δ / 2)
    (hsmall : (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * (3 / 2 * δ) ^ (-3 : ℝ) ≤ 1)
    (hMΦ : 0 ≤ MΦ) (hMR : 0 ≤ MR) (hMFl : 0 ≤ MFl)
    (hF : SymW (Ici (3 / 2 * δ)) (pw MΦ (1 / 2) (3 / 2)) KΦ F)
    (hR : SymW (Ici (3 / 2 * δ)) (pw MR (-1) 0) KR (fun x => R x - 1))
    (hFl : SymW (Ici (3 / 2 * δ)) (pw MFl (3 / 2) (3 / 2)) KFl Fl) :
    BumpProfile (3 / 2) δ
      (MΦ * MR + |K1 * c⁻¹ ^ 2| * (MΦ * (MR + 2)) + |K1 * c⁻¹| * (MΦ * (MR + 2)) + |K3 * c⁻¹| * MFl)
      (5 / 2) (3 / 2) (KpHhatTot Kχ KΦ KR KFl) (hhatBump χ c δ s K1 K3 (fun x => F x * R x) F Fl) := by
  obtain ⟨p1, p2, p3, p4⟩ := hhatBump_pieces hχ hKχ (c := c) (δ := δ) (s := s) (K1 := K1) (K3 := K3)
    (MΦ := MΦ) (αΦ := 1 / 2) (βΦ := 3 / 2) (MR := MR) (MFl := MFl) (αFl := 3 / 2) (βFl := 3 / 2)
    hδ hs hsmall hMR hF hR hFl
  have hx0 : 0 < 3 / 2 * δ := by positivity
  have hxpos : ∀ x ∈ Ici (3 / 2 * δ), 0 < x := fun x hx => lt_of_lt_of_le hx0 hx
  set m1 := MΦ * MR
  set m2 := |K1 * c⁻¹ ^ 2| * (MΦ * (MR + 2))
  set m3 := |K1 * c⁻¹| * (MΦ * (MR + 2))
  set m4 := |K3 * c⁻¹| * MFl
  have n1 : 0 ≤ m1 := mul_nonneg hMΦ hMR
  have n2 : 0 ≤ m2 := mul_nonneg (abs_nonneg _) (mul_nonneg hMΦ (by linarith))
  have n3 : 0 ≤ m3 := mul_nonneg (abs_nonneg _) (mul_nonneg hMΦ (by linarith))
  have n4 : 0 ≤ m4 := mul_nonneg (abs_nonneg _) hMFl
  set mtot := m1 + m2 + m3 + m4
  have q1 := p1.of_le (w' := pw mtot (5 / 2) (3 / 2)) (fun x hx => pw_le_pw (by linarith) n1
    (by norm_num) (by norm_num) (hxpos x hx)) (fun _ => le_rfl)
  have q2 := p2.of_le (w' := pw mtot (5 / 2) (3 / 2)) (fun x hx => pw_le_pw (by linarith) n2
    (by norm_num) (by norm_num) (hxpos x hx)) (fun _ => le_rfl)
  have q3 := p3.of_le (w' := pw mtot (5 / 2) (3 / 2)) (fun x hx => pw_le_pw (by linarith) n3
    (by norm_num) (by norm_num) (hxpos x hx)) (fun _ => le_rfl)
  have q4 := p4.of_le (w' := pw mtot (5 / 2) (3 / 2)) (fun x hx => pw_le_pw (by linarith) n4
    (by norm_num) (by norm_num) (hxpos x hx)) (fun _ => le_rfl)
  have hsum := ((q1.add q2).add q3).add q4
  have hfin := hsum.congr (U := univ) isOpen_univ (subset_univ _)
    (g := hhatBump χ c δ s K1 K3 (fun x => F x * R x) F Fl) fun x _ => by
      simp only [hhatBump, physEta]; ring
  refine hfin.toBumpProfile (by positivity) ?_
  intro x hx
  have hx3 : x / (3 * δ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  simp only [hhatBump, hχ.zero _ hx3, zero_mul]

/-! ### 2. Concrete Cohn--Elkies bump `B_ĥ` of `(fct:Bh-def)` -/

/-- **The second floor-trimming bump `B_ĥ` of the Cohn--Elkies pair** (`(fct:Bh-def)`):
```
ceHhatBump χ h K1 K3 c L =
  χ(L / (3 δ_L)) [ γ(L̃) ((1 + η(L)) I_osc^{ĥ,D^{CE}}(L̃) − (1 − η(L)) I_fl^{ĥ}(L̃)) + K₃ c⁻¹ I_fl(L) ]
```
Argument order `(K1 K3 c L)` matches `ReflBumpProfileHyp (ceHhatBump χ h K1 K3)`. -/
noncomputable def ceHhatBump (χ : ℝ → ℝ) {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4)
    (K1 K3 c : ℝ) (L : ℝ) : ℝ :=
  hhatBump χ c (physDelta c) (physShift (-1) c) K1 K3
    (fun x => hhatIoscD h c (x - physShift (-1) c))
    (fun x => uctIflHhat (x - physShift (-1) c))
    uctIfl L

/-- **Concrete four-piece decomposition of `B_ĥ`** (`ceHhatBump`):
for `χ` (`IsCutoff χ`), `K₄ ≥ 1`, and `h : FctWarpSolveStmtK .ce K4`, there exist constants
`c_d, a₀, a₁, M1, M2_0, M3_0, M4_0` and sequences `K1_k, K2_k, K3_k, K4_k, K_B` (all independent of
`K₁, K₃, c`) such that for all `K₁, K₃ ∈ ℝ` and `c ≥ c_d`, `ceHhatBump χ h K1 K3 c` splits as
`p1 + p2 + p3 + p4` where each piece vanishes below `3δ/2`, obeys both `SymW (Ici (3δ/2)) (pw ...)`
and `BSym`, and the sum obeys `BumpProfile (3/2) δ M_tot (5/2) (3/2) K_B` with
`M_tot = M1 + M2_0 |K₁| c⁻² + M3_0 |K₁| c⁻¹ + M4_0 |K₃| c⁻¹`. -/
theorem ceHhatBump_decomp {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) :
    ∃ (c_d a₀ a₁ M1 M2_0 M3_0 M4_0 : ℝ) (K1_k K2_k K3_k K4_k K_B : ℕ → ℝ),
      2 ≤ c_d ∧ 0 < a₀ ∧ 0 < a₁ ∧ 0 ≤ M1 ∧ 0 ≤ M2_0 ∧ 0 ≤ M3_0 ∧ 0 ≤ M4_0 ∧ (∀ r, 0 ≤ K_B r) ∧
      ∀ (K1 K3 c : ℝ), c_d ≤ c →
        let δ := physDelta c
        let s := physShift (-1) c
        let F := fun x => uctIflHhat (x - s)
        let O := fun x => hhatIoscD h c (x - s)
        let R := fun x => O x / F x
        let p1 : ℝ → ℝ := fun x => χ (x / (3 * δ)) * physGamma c s x * (F x * R x - F x)
        let p2 : ℝ → ℝ := fun x => χ (x / (3 * δ)) * physGamma c s x * (K1 * c⁻¹ ^ 2 * x ^ (-2 : ℝ) * (F x * R x + F x))
        let p3 : ℝ → ℝ := fun x => χ (x / (3 * δ)) * physGamma c s x * (K1 * c⁻¹ * (F x * R x + F x))
        let p4 : ℝ → ℝ := fun x => χ (x / (3 * δ)) * (K3 * c⁻¹ * uctIfl x)
        (a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ ∧ δ ≤ a₁ * c ^ (-(1 / 2 : ℝ)) ∧ a₀ ≤ Real.sqrt c * δ ∧
          0 < δ ∧ δ ≤ 1 ∧ 3 / 2 * δ ≤ 1 ∧ 6 * δ ≤ 1 ∧ |s| ≤ 3 / 2 * δ / 2 ∧
          (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * (3 / 2 * δ) ^ (-3 : ℝ) ≤ 1) ∧
        (ceHhatBump χ h K1 K3 c = fun x => p1 x + p2 x + p3 x + p4 x) ∧
        (∀ x, x < 3 / 2 * δ → p1 x = 0 ∧ p2 x = 0 ∧ p3 x = 0 ∧ p4 x = 0) ∧
        SymW (Ici (3 / 2 * δ)) (pw M1 (-(1 / 2)) (3 / 2)) K1_k p1 ∧
        SymW (Ici (3 / 2 * δ)) (pw (M2_0 * |K1| * c⁻¹ ^ 2) (5 / 2) (7 / 2)) K2_k p2 ∧
        SymW (Ici (3 / 2 * δ)) (pw (M3_0 * |K1| * c⁻¹) (1 / 2) (3 / 2)) K3_k p3 ∧
        SymW (Ici (3 / 2 * δ)) (pw (M4_0 * |K3| * c⁻¹) (3 / 2) (3 / 2)) K4_k p4 ∧
        BSym δ M1 (-(1 / 2)) (3 / 2) K1_k p1 ∧
        BSym δ (M2_0 * |K1| * c⁻¹ ^ 2) (5 / 2) (7 / 2) K2_k p2 ∧
        BSym δ (M3_0 * |K1| * c⁻¹) (1 / 2) (3 / 2) K3_k p3 ∧
        BSym δ (M4_0 * |K3| * c⁻¹) (3 / 2) (3 / 2) K4_k p4 ∧
        BumpProfile (3 / 2) δ (M1 + M2_0 * |K1| * c⁻¹ ^ 2 + M3_0 * |K1| * c⁻¹ + M4_0 * |K3| * c⁻¹)
          (5 / 2) (3 / 2) K_B (ceHhatBump χ h K1 K3 c) := by
  obtain ⟨Kχ, hKχ⟩ := hχ.exists_bound
  obtain ⟨cs, a₀, a₁, hcs1, ha₀, hsc⟩ :=
    physDatum_scalesK .ce (fun ε c => ctDelta5 ε c) ⟨0, 0, fun ε c _ _ => by simp⟩
  obtain ⟨cR, MR, KR, hMR, hR⟩ := hhatR_L_symW hK4 h
  set c_d : ℝ := max (max cs cR) 2
  have ha₁ : 0 < a₁ := by
    obtain ⟨_, _, _, _, _, _, hlo, hhi, _⟩ := hsc (-1) cs rfl le_rfl
    have hcpos : 0 < cs ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith [mul_pos ha₀ hcpos]
  set MΦ : ℝ := 2 * uctAlphaHhat
  have hMΦ : 0 ≤ MΦ := by have : 0 < uctAlphaHhat := uctAlphaH_pos; dsimp only [MΦ]; positivity
  set MFl : ℝ := |uctAlphaFl|
  have hMFl : 0 ≤ MFl := abs_nonneg _
  set M1 : ℝ := MΦ * MR
  set M2_0 : ℝ := MΦ * (MR + 2)
  set M3_0 : ℝ := MΦ * (MR + 2)
  set M4_0 : ℝ := MFl
  have hKB_nn : ∀ r, 0 ≤ KpHhatTot Kχ KhhatF KR (Kpow (-(3 / 2))) r := by
    have hKχ0 : ∀ r, 0 ≤ Kχ r := fun r => (abs_nonneg _).trans (hKχ r 0)
    have hKgam0 : ∀ r, 0 ≤ Kgam r := fun r => add_nonneg (Kone_nonneg r) (Kpow_nonneg (-3) r)
    have hKhhatF0 : ∀ r, 0 ≤ KhhatF r := Kmul_nonneg (Kpow_nonneg _) (fun r => by positivity)
    have hKR0 : ∀ r, 0 ≤ KR r := (hR le_rfl).K_nonneg
    intro r
    unfold KpHhatTot KpDiff KpMar1 KpMar2 KpHhatFl
    exact add_nonneg (add_nonneg (add_nonneg
      (Kmul_nonneg (Kmul_nonneg hKχ0 hKgam0) (Kmul_nonneg hKhhatF0 hKR0) r)
      (Kmul_nonneg (Kmul_nonneg hKχ0 hKgam0)
        (Kmul_nonneg (Kpow_nonneg (-2)) (Kmul_nonneg hKhhatF0 (fun i => add_nonneg (hKR0 i) (Kone_nonneg i)))) r))
      (Kmul_nonneg (Kmul_nonneg hKχ0 hKgam0)
        (Kmul_nonneg Kone_nonneg (Kmul_nonneg hKhhatF0 (fun i => add_nonneg (hKR0 i) (Kone_nonneg i)))) r))
      (Kmul_nonneg hKχ0 (Kpow_nonneg (-(3 / 2))) r)
  refine ⟨c_d, a₀, a₁, M1, M2_0, M3_0, M4_0,
    KpDiff Kχ KhhatF KR, KpMar1 Kχ KhhatF KR, KpMar2 Kχ KhhatF KR,
    KpHhatFl Kχ (Kpow (-(3 / 2))), KpHhatTot Kχ KhhatF KR (Kpow (-(3 / 2))),
    le_max_right _ _, ha₀, ha₁, by positivity, by positivity, by positivity, hMFl, hKB_nn,
    fun K1 K3 c hc => ?_⟩
  have hcs' : cs ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcR' : cR ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc2 : 2 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  obtain ⟨hδ0, hδ32, hs_le, -, -, hsmall, hδ_lo, hδ_hi, h6δ⟩ := hsc (-1) c rfl hcs'
  have hδ1 : physDelta c ≤ 1 := by linarith
  have hsqrt_δ : a₀ ≤ Real.sqrt c * physDelta c := by
    have hmul := mul_le_mul_of_nonneg_left hδ_lo (Real.sqrt_nonneg c)
    have hsq : Real.sqrt c * c ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc0]; norm_num
    calc a₀ = a₀ * 1 := (mul_one a₀).symm
      _ = Real.sqrt c * (a₀ * c ^ (-(1 / 2 : ℝ))) := by linear_combination -a₀ * hsq
      _ ≤ Real.sqrt c * physDelta c := hmul
  set δ := physDelta c
  set s := physShift (-1) c
  set F : ℝ → ℝ := fun x => uctIflHhat (x - s)
  set O : ℝ → ℝ := fun x => hhatIoscD h c (x - s)
  set R : ℝ → ℝ := fun x => O x / F x
  have hx0 : 0 < 3 / 2 * δ := by positivity
  have hFsym : SymW (Ici (3 / 2 * δ)) (pw MΦ (1 / 2) (3 / 2)) KhhatF F :=
    hhatF_sym hx0 hδ32 hs_le
  have hRsym : SymW (Ici (3 / 2 * δ)) (pw MR (-1) 0) KR (fun x => R x - 1) := hR hcR'
  have hFlsym : SymW (Ici (3 / 2 * δ)) (pw MFl (3 / 2) (3 / 2)) (Kpow (-(3 / 2))) uctIfl :=
    hhatFl_sym hx0
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hhatBump_pieces hχ hKχ (c := c) (δ := δ) (s := s) (K1 := K1) (K3 := K3)
    (MΦ := MΦ) (αΦ := 1 / 2) (βΦ := 3 / 2) (MR := MR) (MFl := MFl) (αFl := 3 / 2) (βFl := 3 / 2)
    hδ0 hs_le hsmall hMR hFsym hRsym hFlsym
  have hBeq_FR : ceHhatBump χ h K1 K3 c = hhatBump χ c δ s K1 K3 (fun x => F x * R x) F uctIfl := by
    funext x
    by_cases hx : 3 / 2 * δ ≤ x
    · have hxs : 0 < x - s := by linarith [(abs_le.mp hs_le).2]
      have hFpos : F x ≠ 0 := (uctIflHhat_pos hxs).ne'
      simp only [ceHhatBump, hhatBump, R]
      rw [mul_div_cancel₀ _ hFpos]
    · have hx3 : x / (3 * δ) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith [not_le.mp hx]
      have hx3' : x / (3 * physDelta c) ≤ 1 / 2 := hx3
      simp only [ceHhatBump, hhatBump, hχ.zero _ hx3', hχ.zero _ hx3, zero_mul]
  have hBeq4 : ceHhatBump χ h K1 K3 c = fun x =>
      (χ (x / (3 * δ)) * physGamma c s x * (F x * R x - F x)) +
      (χ (x / (3 * δ)) * physGamma c s x * (K1 * c⁻¹ ^ 2 * x ^ (-2 : ℝ) * (F x * R x + F x))) +
      (χ (x / (3 * δ)) * physGamma c s x * (K1 * c⁻¹ * (F x * R x + F x))) +
      (χ (x / (3 * δ)) * (K3 * c⁻¹ * uctIfl x)) := by
    rw [hBeq_FR]
    funext x
    simp only [hhatBump, physEta]
    ring
  have hsup : ∀ x, x < 3 / 2 * δ →
      (χ (x / (3 * δ)) * physGamma c s x * (F x * R x - F x)) = 0 ∧
      (χ (x / (3 * δ)) * physGamma c s x * (K1 * c⁻¹ ^ 2 * x ^ (-2 : ℝ) * (F x * R x + F x))) = 0 ∧
      (χ (x / (3 * δ)) * physGamma c s x * (K1 * c⁻¹ * (F x * R x + F x))) = 0 ∧
      (χ (x / (3 * δ)) * (K3 * c⁻¹ * uctIfl x)) = 0 := by
    intro x hx
    have hx3 : x / (3 * δ) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    simp [hχ.zero _ hx3]
  have hc_inv_nn : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  have hm2_eq : |K1 * c⁻¹ ^ 2| * (MΦ * (MR + 2)) = M2_0 * |K1| * c⁻¹ ^ 2 := by
    rw [abs_mul, abs_pow, abs_of_nonneg hc_inv_nn]; dsimp only [M2_0]; ring
  have hm3_eq : |K1 * c⁻¹| * (MΦ * (MR + 2)) = M3_0 * |K1| * c⁻¹ := by
    rw [abs_mul, abs_of_nonneg hc_inv_nn]; dsimp only [M3_0]; ring
  have hm4_eq : |K3 * c⁻¹| * MFl = M4_0 * |K3| * c⁻¹ := by
    rw [abs_mul, abs_of_nonneg hc_inv_nn]; dsimp only [M4_0]; ring
  have ha1_eq : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
  have ha2_eq : (1 / 2 : ℝ) + 2 = 5 / 2 := by norm_num
  have hb2_eq : (3 / 2 : ℝ) + 2 = 7 / 2 := by norm_num
  rw [ha1_eq] at hp1
  rw [hm2_eq, ha2_eq, hb2_eq] at hp2
  rw [hm3_eq] at hp3
  rw [hm4_eq] at hp4
  have hprof := hhatBump_profile hχ hKχ (c := c) (δ := δ) (s := s) (K1 := K1) (K3 := K3)
    hδ0 hs_le hsmall hMΦ hMR hMFl hFsym hRsym hFlsym
  rw [hm2_eq, hm3_eq, hm4_eq, ← hBeq_FR] at hprof
  refine ⟨⟨hδ_lo, hδ_hi, hsqrt_δ, hδ0, hδ1, hδ32, h6δ, hs_le, hsmall⟩,
    hBeq4, hsup, hp1, hp2, hp3, hp4,
    BSym_of_symW hp1 hδ0 (by positivity) (by norm_num) (fun x hx => (hsup x hx).1),
    BSym_of_symW hp2 hδ0 (by positivity) (by norm_num) (fun x hx => (hsup x hx).2.1),
    BSym_of_symW hp3 hδ0 (by positivity) (by norm_num) (fun x hx => (hsup x hx).2.2.1),
    BSym_of_symW hp4 hδ0 (by positivity) (by norm_num) (fun x hx => (hsup x hx).2.2.2),
    hprof⟩

/-! ### 3. Deliverable 1: `ReflBumpProfileHyp` and admissibility for `ceHhatBump` -/

/-- **`ReflBumpProfileHyp` for `B_ĥ` (`ceHhatBump`)**:
discharges the uniform reflected-bump profile hypothesis of `fct_ce_negh_mid_pos` for the concrete
second floor-trimming bump `(fct:Bh-def)` of the Cohn--Elkies pair. -/
theorem ceHhatBump_reflBumpProfileHyp {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) (K1 K3 : ℝ) :
    ReflBumpProfileHyp (ceHhatBump χ h K1 K3) := by
  obtain ⟨c_d, a₀, a₁, M1, M2_0, M3_0, M4_0, K1_k, K2_k, K3_k, K4_k, K_B,
    hcd2, _, _, hM1, hM2, hM3, hM4, hKB_nn, hdec⟩ := ceHhatBump_decomp hχ hK4 h
  set M_hat : ℝ := M1 + M2_0 * |K1| + M3_0 * |K1| + M4_0 * |K3|
  refine ⟨M_hat, 5 / 2, 3 / 2, c_d, K_B, by positivity, le_rfl, hcd2, fun {c} hc => ?_⟩
  obtain ⟨⟨_, _, _, hδ0, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _, _, hprof⟩ := hdec K1 K3 c hc
  have hc1 : 1 ≤ c := by linarith
  have hci : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  have hci0 : 0 ≤ c⁻¹ := inv_nonneg.mpr (by linarith)
  have hci2 : c⁻¹ ^ 2 ≤ 1 := by nlinarith
  have hM_le : M1 + M2_0 * |K1| * c⁻¹ ^ 2 + M3_0 * |K1| * c⁻¹ + M4_0 * |K3| * c⁻¹ ≤ M_hat := by
    have h1 : M2_0 * |K1| * c⁻¹ ^ 2 ≤ M2_0 * |K1| * 1 := mul_le_mul_of_nonneg_left hci2 (by positivity)
    have h2 : M3_0 * |K1| * c⁻¹ ≤ M3_0 * |K1| * 1 := mul_le_mul_of_nonneg_left hci (by positivity)
    have h3 : M4_0 * |K3| * c⁻¹ ≤ M4_0 * |K3| * 1 := mul_le_mul_of_nonneg_left hci (by positivity)
    dsimp only [M_hat]; linarith
  refine ⟨hprof.smooth, hprof.support, fun k x hx hx1 => ?_, fun k x hx1 => ?_⟩
  · have hxp : 0 < x := lt_of_lt_of_le (by positivity) hx
    exact (hprof.near k x hx hx1).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (hKB_nn k)) (Real.rpow_nonneg hxp.le _)
  · exact (hprof.far k x hx1).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (hKB_nn k)) (Real.rpow_nonneg (by linarith) _)

/-- **Strip admissibility of `bumpDW c (ceHhatBump χ h K1 K3 c)` and its reflection**
(`fct:bump-5` (1), `uct:admiss` with `α = 1/2`), uniform in `c ≥ c₀`. -/
theorem ceHhatBump_stripAdmissFull {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) (K1 K3 : ℝ) :
    ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      StripAdmissFullData (1 / 2) (bumpDW c (ceHhatBump χ h K1 K3 c)) ∧
      StripAdmissFullData (1 / 2) (fun ζ => bumpDW c (ceHhatBump χ h K1 K3 c) (1 - ζ)) := by
  obtain ⟨c_d, _, _, M1, M2_0, M3_0, M4_0, _, _, _, _, K_B,
    hcd2, _, _, hM1, hM2, hM3, hM4, _, hdec⟩ := ceHhatBump_decomp hχ hK4 h
  refine ⟨c_d, hcd2, fun {c} hc => ?_⟩
  obtain ⟨⟨_, _, _, hδ0, hδ1, hδ32, _, _, _⟩, _, _, _, _, _, _, _, _, _, _, hprof⟩ := hdec K1 K3 c hc
  have hc0 : 0 < c := by linarith
  have hM : 0 ≤ M1 + M2_0 * |K1| * c⁻¹ ^ 2 + M3_0 * |K1| * c⁻¹ + M4_0 * |K3| * c⁻¹ := by positivity
  have hadm := bump_stripAdmissFull (b := 3 / 2) (by norm_num) le_rfl K_B hδ0 hδ1 hδ32 hM hc0 hprof
  exact ⟨hadm, hadm.reflect⟩

/-- **Instantiation of `fct_ce_negh_mid_pos` with the concrete `B_ĥ = ceHhatBump`**
(discharging the `ReflBumpProfileHyp` hypothesis of `FctCeMidPos.fct_ce_negh_mid_pos`). -/
theorem fct_ce_negh_mid_pos_concrete_bhat {χ : ℝ → ℝ} (hχ : IsCutoff χ) :
    ∃ K4z Kst : ℝ, 1 ≤ K4z ∧ 1 ≤ Kst ∧
      ∀ {K4 : ℝ}, K4z ≤ K4 → ∀ (h : FctWarpSolveStmtK .ce K4) {Kfl : ℝ}, Kst ≤ Kfl →
      ∃ Sw K0_mid : ℝ, 900 ≤ Sw ∧ 1 ≤ K0_mid ∧
        ∀ {K0 K1 K2 K3 Kd : ℝ}, K0_mid ≤ K0 → 0 ≤ K1 → 0 ≤ K2 → 0 < Kd →
        ∀ {Wg1 : ℝ → ℂ → ℂ},
          FctG1MidHyp .ce (fun _ c ξ => normDensity (Wg1 c) c ξ) →
        ∃ c₀ : ℝ, 15000 ≤ c₀ ∧
          ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 < Δ →
            0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
            StripAdmissFullData (1 / 2)
              (ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c) →
            StripAdmissFullData (1 / 2) (Wg1 c) →
            Sw * c ^ (-(2 / 3 : ℝ)) ≤ Real.log (π ^ 2 * Δ / c) →
            Real.log (π ^ 2 * Δ / c) ≤ 3 * physDelta c →
            0 < normDensity (ceWnegh h Wg1 (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d)
                c (Δ / c) ∧
            0 < admissF c (ceWnegh h Wg1 (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) Δ := by
  obtain ⟨K4z, Kst, hK4z1, hKst1, hmain⟩ := fct_ce_negh_mid_pos hχ
  refine ⟨K4z, Kst, hK4z1, hKst1, fun {K4} hK4z h {Kfl} hKfl => ?_⟩
  obtain ⟨Sw, K0_mid, hSw, hK0, hinner⟩ := hmain hK4z h hKfl
  exact ⟨Sw, K0_mid, hSw, hK0, fun {K0 K1 K2 K3 Kd} hK0' hK1 hK2 hKd {Wg1} hG =>
    hinner hK0' hK1 hK2 hKd hG (ceHhatBump_reflBumpProfileHyp hχ (hK4z1.trans hK4z) h K1 K3)⟩

/-- info: 'FormalResearch.SignUncertainty.ceHhatBump_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ceHhatBump_decomp

/-- info: 'FormalResearch.SignUncertainty.ceHhatBump_reflBumpProfileHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ceHhatBump_reflBumpProfileHyp

/-- info: 'FormalResearch.SignUncertainty.ceHhatBump_stripAdmissFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ceHhatBump_stripAdmissFull

/-- info: 'FormalResearch.SignUncertainty.fct_ce_negh_mid_pos_concrete_bhat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_negh_mid_pos_concrete_bhat

end FormalResearch.SignUncertainty
