module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZNuV

/-!
# SPIN-Z Part A: uniform lattice sum inequality on shells (`spinnotes:L0b`(1))

Proves the shell lattice-sum estimate used in the `nu_V` half of `spinnotes:L0b`(1)
(`spinning_integer_liouville.tex`, lines 62–64): uniformly for all `rR : ℝ` and `u : ℝ`,

`∑' R : ℕ, (if 1 ≤ R then ∑ J ∈ shellFinset rR R, 1 / (1 + R |r_{L,J}(rR) - u|)^2 else 0) ≤ 76`.

The proof splits into near shells `|R - u| ≤ 2` (at most 5 shells, each bounded by `12` using the
spacing `r_{L,J+1} - r_{L,J} ≥ 1 / (2R)` and elementary telescoping) and far shells `|R - u| > 2`
(at most `R + 1 ≤ 2R` points per shell at distance `≥ |R - u| / 2`, contributing `≤ 8 / (R - u)^2`).
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The finite set of spins `J : ℕ` on shell `R : ℕ` (`r_{L,J}(rR) ∈ [R, R + 1)`). -/
noncomputable def shellFinset (rR : ℝ) (R : ℕ) : Finset ℕ :=
  (Finset.range ((R + 1) ^ 2 + 1)).filter fun J => (R : ℝ) ≤ rLJ rR J ∧ rLJ rR J < (R : ℝ) + 1

lemma mem_shellFinset {rR : ℝ} {R J : ℕ} :
    J ∈ shellFinset rR R ↔ (R : ℝ) ≤ rLJ rR J ∧ rLJ rR J < (R : ℝ) + 1 := by
  unfold shellFinset
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro ⟨_, hlt⟩
  have hsq : rR ^ 2 + 2 * (J : ℝ) < ((R : ℝ) + 1) ^ 2 := by
    rw [← rLJ_sq]
    exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (rR ^ 2 + 2 * (J : ℝ))]) hlt
  have hJ : (J : ℝ) < ((R + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast; nlinarith [sq_nonneg rR]
  have hJnat : J < (R + 1) ^ 2 := by exact_mod_cast hJ
  omega

/-- Every shell `[R, R + 1)` contains at most `R + 1` spin indices `J : ℕ`. -/
lemma card_shellFinset_le (rR : ℝ) (R : ℕ) : (shellFinset rR R).card ≤ R + 1 := by
  by_cases hne : (shellFinset rR R).Nonempty
  · let J0 := (shellFinset rR R).min' hne
    have hJ0 : J0 ∈ shellFinset rR R := Finset.min'_mem _ hne
    have hsub : shellFinset rR R ⊆ Finset.Icc J0 (J0 + R) := by
      intro J hJ
      rw [Finset.mem_Icc]
      refine ⟨Finset.min'_le _ _ hJ, ?_⟩
      obtain ⟨hL0, _⟩ := mem_shellFinset.mp hJ0
      obtain ⟨_, hU⟩ := mem_shellFinset.mp hJ
      have hsq0 : (R : ℝ) ^ 2 ≤ rR ^ 2 + 2 * (J0 : ℝ) := by
        rw [← rLJ_sq]; exact sq_le_sq' (by linarith [Real.sqrt_nonneg (rR ^ 2 + 2 * (J0 : ℝ))]) hL0
      have hsqU : rR ^ 2 + 2 * (J : ℝ) < ((R : ℝ) + 1) ^ 2 := by
        rw [← rLJ_sq]; exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (rR ^ 2 + 2 * (J : ℝ))]) hU
      have hdiff : 2 * ((J : ℝ) - (J0 : ℝ)) < 2 * (R : ℝ) + 1 := by nlinarith
      have hdiff_nat : 2 * J < 2 * J0 + 2 * R + 1 := by
        have : (2 * J : ℝ) < (2 * J0 + 2 * R + 1 : ℝ) := by linarith
        exact_mod_cast this
      omega
    calc (shellFinset rR R).card ≤ (Finset.Icc J0 (J0 + R)).card := Finset.card_le_card hsub
      _ = R + 1 := by rw [Nat.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- Spacing on shell `R ≥ 1`: for `J₁ ≤ J₂` in `shellFinset rR R`,
`R * (r_{L,J₂} - r_{L,J₁}) ≥ (J₂ - J₁) / 2`. -/
lemma shell_spacing {rR : ℝ} {R J₁ J₂ : ℕ} (hR : 1 ≤ R)
    (h1 : J₁ ∈ shellFinset rR R) (h2 : J₂ ∈ shellFinset rR R) (hle : J₁ ≤ J₂) :
    ((J₂ - J₁ : ℕ) : ℝ) / 2 ≤ (R : ℝ) * (rLJ rR J₂ - rLJ rR J₁) := by
  obtain ⟨_, hU1⟩ := mem_shellFinset.mp h1
  obtain ⟨_, hU2⟩ := mem_shellFinset.mp h2
  have hprod : (rLJ rR J₂ - rLJ rR J₁) * (rLJ rR J₂ + rLJ rR J₁) = 2 * ((J₂ - J₁ : ℕ) : ℝ) := by
    have hsub : rLJ rR J₂ ^ 2 - rLJ rR J₁ ^ 2 = 2 * ((J₂ : ℝ) - (J₁ : ℝ)) := by
      rw [rLJ_sq, rLJ_sq]; ring
    rw [Nat.cast_sub hle]
    nlinarith
  have hsum_le : rLJ rR J₂ + rLJ rR J₁ ≤ 4 * (R : ℝ) := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have hdiff_nn : 0 ≤ rLJ rR J₂ - rLJ rR J₁ := by
    unfold rLJ
    have : (J₁ : ℝ) ≤ (J₂ : ℝ) := by exact_mod_cast hle
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  nlinarith

/-- Elementary telescoping bound: `∑_{k ∈ range N} 1 / (1 + k / 2)^2 ≤ 6`. -/
lemma sum_inv_one_add_half_sq_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / (1 + (k : ℝ) / 2) ^ 2 ≤ 6 := by
  have htel : ∀ M : ℕ, ∑ k ∈ Finset.Ico 2 M, (1 : ℝ) / (1 + (k : ℝ) / 2) ^ 2 ≤ 4 := by
    intro M
    have hstep : ∀ k ∈ Finset.Ico 2 M,
        (1 : ℝ) / (1 + (k : ℝ) / 2) ^ 2 ≤ 4 * ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
      have hdiff : (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
        field_simp; ring
      rw [hdiff, show 4 * (1 / (((k : ℝ) - 1) * (k : ℝ))) = 4 / (((k : ℝ) - 1) * (k : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc ∑ k ∈ Finset.Ico 2 M, (1 : ℝ) / (1 + (k : ℝ) / 2) ^ 2
        ≤ ∑ k ∈ Finset.Ico 2 M, 4 * ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 4 * ∑ k ∈ Finset.Ico 2 M, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ 4 * 1 := by
          gcongr
          rcases le_or_gt M 2 with hM | hM
          · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num
          · have hsum_tel : ∀ n : ℕ, 2 ≤ n →
                ∑ k ∈ Finset.Ico 2 n, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
                  1 - 1 / ((n : ℝ) - 1) := by
              intro n hn
              induction n, hn using Nat.le_induction with
              | base => simp; norm_num
              | succ m hm ih =>
                rw [Finset.sum_Ico_succ_top hm, ih]
                push_cast; ring
            rw [hsum_tel M (by omega)]
            have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ M)
            have : (0 : ℝ) ≤ 1 / ((M : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
            linarith
      _ = 4 := by ring
  rcases le_or_gt N 2 with hN | hN
  · have hsub : Finset.range N ⊆ {0, 1} := by
      intro k hk; rw [Finset.mem_range] at hk; simp; omega
    calc ∑ k ∈ Finset.range N, (1 : ℝ) / (1 + (k : ℝ) / 2) ^ 2
        ≤ ∑ k ∈ ({0, 1} : Finset ℕ), (1 : ℝ) / (1 + (k : ℝ) / 2) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 6 := by norm_num
  · have hsplit : Finset.range N = Finset.range 2 ∪ Finset.Ico 2 N := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 => by
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega)]
    have h01 : ∑ k ∈ Finset.range 2, (1 : ℝ) / (1 + (k : ℝ) / 2) ^ 2 ≤ 2 := by
      norm_num [Finset.sum_range_succ]
    linarith [htel N]

/-- Elementary telescoping bound: `∑_{k ∈ range N} 1 / (k + 2)^2 ≤ 1`. -/
lemma sum_inv_add_two_sq_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 := by
  have hstep : ∀ k ∈ Finset.range N,
      (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
    intro k _
    have hdiff : (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
        1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp; ring
    rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 2) ^ 2
      ≤ ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
        Finset.sum_le_sum hstep
    _ = 1 - 1 / ((N : ℝ) + 1) := by
        clear hstep
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
        linarith

/-- Single-shell bound (valid for every shell `R ≥ 1` and every `rR, u : ℝ`):
`∑_{J ∈ shellFinset rR R} 1 / (1 + R |r_{L,J} - u|)^2 ≤ 12`. -/
lemma shell_sum_le_twelve {rR : ℝ} {R : ℕ} (hR : 1 ≤ R) (u : ℝ) :
    ∑ J ∈ shellFinset rR R, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2 ≤ 12 := by
  let Spos := (shellFinset rR R).filter fun J => u ≤ rLJ rR J
  let Sneg := (shellFinset rR R).filter fun J => rLJ rR J < u
  have hdisj : Disjoint Spos Sneg :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h1 h2
  have hunion : shellFinset rR R = Spos ∪ Sneg := by
    ext J; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hJ; rcases le_or_gt u (rLJ rR J) with h | h
      · left; exact ⟨hJ, h⟩
      · right; exact ⟨hJ, h⟩
    · rintro (⟨hJ, _⟩ | ⟨hJ, _⟩) <;> exact hJ
  rw [hunion, Finset.sum_union hdisj]
  have hpos_le : ∑ J ∈ Spos, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2 ≤ 6 := by
    by_cases hne : Spos.Nonempty
    · let J0 := Spos.min' hne
      have hJ0_mem : J0 ∈ Spos := Finset.min'_mem _ hne
      have hJ0_sh : J0 ∈ shellFinset rR R := (Finset.mem_filter.mp hJ0_mem).1
      have hJ0_u : u ≤ rLJ rR J0 := (Finset.mem_filter.mp hJ0_mem).2
      have hterm : ∀ J ∈ Spos,
          (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2 ≤
            (1 : ℝ) / (1 + ((J - J0 : ℕ) : ℝ) / 2) ^ 2 := by
        intro J hJ
        have hJ_sh : J ∈ shellFinset rR R := (Finset.mem_filter.mp hJ).1
        have hJ_u : u ≤ rLJ rR J := (Finset.mem_filter.mp hJ).2
        have hJ_ge : J0 ≤ J := Finset.min'_le _ _ hJ
        have hsp := shell_spacing hR hJ0_sh hJ_sh hJ_ge
        have habs : rLJ rR J - rLJ rR J0 ≤ |rLJ rR J - u| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hJ_u)]; linarith
        have hmul : ((J - J0 : ℕ) : ℝ) / 2 ≤ (R : ℝ) * |rLJ rR J - u| :=
          hsp.trans (mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg R))
        gcongr
      have hinj : Set.InjOn (fun J : ℕ => J - J0) (Spos : Set ℕ) := by
        intro J1 h1 J2 h2 heq
        dsimp only at heq
        have hge1 : J0 ≤ J1 := Finset.min'_le _ _ h1
        have hge2 : J0 ≤ J2 := Finset.min'_le _ _ h2
        omega
      let N := Spos.sup id + 1
      have hsub : Spos.image (fun J : ℕ => J - J0) ⊆ Finset.range N := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨J, hJ, rfl⟩
        rw [Finset.mem_range]
        have hle : J ≤ Spos.sup id := Finset.le_sup (f := id) hJ
        omega
      have himg_eq : ∑ k ∈ Spos.image (fun J : ℕ => J - J0), (1 : ℝ) / (1 + (k : ℝ) / 2) ^ 2 =
          ∑ J ∈ Spos, (1 : ℝ) / (1 + ((J - J0 : ℕ) : ℝ) / 2) ^ 2 :=
        Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (1 + (k : ℝ) / 2) ^ 2) hinj
      calc ∑ J ∈ Spos, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2
          ≤ ∑ J ∈ Spos, (1 : ℝ) / (1 + ((J - J0 : ℕ) : ℝ) / 2) ^ 2 :=
            Finset.sum_le_sum hterm
        _ = ∑ k ∈ Spos.image (fun J : ℕ => J - J0), (1 : ℝ) / (1 + (k : ℝ) / 2) ^ 2 :=
            himg_eq.symm
        _ ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / (1 + (k : ℝ) / 2) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 6 := sum_inv_one_add_half_sq_le N
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num
  have hneg_le : ∑ J ∈ Sneg, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2 ≤ 6 := by
    by_cases hne : Sneg.Nonempty
    · let J1 := Sneg.max' hne
      have hJ1_mem : J1 ∈ Sneg := Finset.max'_mem _ hne
      have hJ1_sh : J1 ∈ shellFinset rR R := (Finset.mem_filter.mp hJ1_mem).1
      have hJ1_u : rLJ rR J1 < u := (Finset.mem_filter.mp hJ1_mem).2
      have hterm : ∀ J ∈ Sneg,
          (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2 ≤
            (1 : ℝ) / (1 + ((J1 - J : ℕ) : ℝ) / 2) ^ 2 := by
        intro J hJ
        have hJ_sh : J ∈ shellFinset rR R := (Finset.mem_filter.mp hJ).1
        have hJ_u : rLJ rR J < u := (Finset.mem_filter.mp hJ).2
        have hJ_le : J ≤ J1 := Finset.le_max' _ _ hJ
        have hsp := shell_spacing hR hJ_sh hJ1_sh hJ_le
        have habs : rLJ rR J1 - rLJ rR J ≤ |rLJ rR J - u| := by
          rw [abs_of_neg (sub_neg.mpr hJ_u)]; linarith
        have hmul : ((J1 - J : ℕ) : ℝ) / 2 ≤ (R : ℝ) * |rLJ rR J - u| :=
          hsp.trans (mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg R))
        gcongr
      have hinj : Set.InjOn (fun J : ℕ => J1 - J) (Sneg : Set ℕ) := by
        intro a ha b hb heq
        dsimp only at heq
        have hle1 : a ≤ J1 := Finset.le_max' _ _ ha
        have hle2 : b ≤ J1 := Finset.le_max' _ _ hb
        omega
      have hsub : Sneg.image (fun J : ℕ => J1 - J) ⊆ Finset.range (J1 + 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨J, _, rfl⟩
        rw [Finset.mem_range]; omega
      have himg_eq : ∑ k ∈ Sneg.image (fun J : ℕ => J1 - J), (1 : ℝ) / (1 + (k : ℝ) / 2) ^ 2 =
          ∑ J ∈ Sneg, (1 : ℝ) / (1 + ((J1 - J : ℕ) : ℝ) / 2) ^ 2 :=
        Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (1 + (k : ℝ) / 2) ^ 2) hinj
      calc ∑ J ∈ Sneg, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2
          ≤ ∑ J ∈ Sneg, (1 : ℝ) / (1 + ((J1 - J : ℕ) : ℝ) / 2) ^ 2 :=
            Finset.sum_le_sum hterm
        _ = ∑ k ∈ Sneg.image (fun J : ℕ => J1 - J), (1 : ℝ) / (1 + (k : ℝ) / 2) ^ 2 :=
            himg_eq.symm
        _ ≤ ∑ k ∈ Finset.range (J1 + 1), (1 : ℝ) / (1 + (k : ℝ) / 2) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 6 := sum_inv_one_add_half_sq_le (J1 + 1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num
  linarith

/-- Far-shell bound: for `R ≥ 1` with `|R - u| > 2`,
`∑_{J ∈ shellFinset rR R} 1 / (1 + R |r_{L,J} - u|)^2 ≤ 8 / (R - u)^2`. -/
lemma far_shell_sum_le {rR : ℝ} {R : ℕ} (hR : 1 ≤ R) {u : ℝ} (hfar : 2 < |(R : ℝ) - u|) :
    ∑ J ∈ shellFinset rR R, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2 ≤
      8 / ((R : ℝ) - u) ^ 2 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hdist : ∀ J ∈ shellFinset rR R, |(R : ℝ) - u| / 2 ≤ |rLJ rR J - u| := by
    intro J hJ
    obtain ⟨hL, hU⟩ := mem_shellFinset.mp hJ
    rcases le_or_gt u (R : ℝ) with h | h
    · have habs1 : |(R : ℝ) - u| = (R : ℝ) - u := abs_of_nonneg (by linarith)
      have habs2 : |rLJ rR J - u| = rLJ rR J - u := abs_of_nonneg (by linarith)
      rw [habs1, habs2]; linarith
    · have habs1 : |(R : ℝ) - u| = u - (R : ℝ) := by
        rw [abs_of_neg (by linarith)]; ring
      rw [habs1] at hfar ⊢
      have habs2 : |rLJ rR J - u| = u - rLJ rR J := by
        rw [abs_of_neg (by linarith)]; ring
      rw [habs2]; linarith
  have hRu_pos : 0 < ((R : ℝ) - u) ^ 2 := by
    have : 0 < |(R : ℝ) - u| := by linarith
    simpa [sq_abs] using sq_pos_of_pos this
  have hterm : ∀ J ∈ shellFinset rR R,
      (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2 ≤
        4 / ((R : ℝ) ^ 2 * ((R : ℝ) - u) ^ 2) := by
    intro J hJ
    have hd := hdist J hJ
    have hden : (R : ℝ) * (|(R : ℝ) - u| / 2) ≤ 1 + (R : ℝ) * |rLJ rR J - u| := by
      have : (R : ℝ) * (|(R : ℝ) - u| / 2) ≤ (R : ℝ) * |rLJ rR J - u| :=
        mul_le_mul_of_nonneg_left hd hRpos.le
      linarith
    have hpos_lhs : 0 < (R : ℝ) * (|(R : ℝ) - u| / 2) := by positivity
    have hsq : ((R : ℝ) * (|(R : ℝ) - u| / 2)) ^ 2 ≤ (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2 :=
      sq_le_sq' (by linarith) hden
    have hsq_eq : ((R : ℝ) * (|(R : ℝ) - u| / 2)) ^ 2 = (R : ℝ) ^ 2 * ((R : ℝ) - u) ^ 2 / 4 := by
      rw [mul_pow, div_pow, sq_abs]; ring
    rw [div_le_div_iff₀ (by positivity) (mul_pos (sq_pos_of_pos hRpos) hRu_pos)]
    nlinarith
  have hcard : ((shellFinset rR R).card : ℝ) ≤ 2 * (R : ℝ) := by
    have h1 : ((shellFinset rR R).card : ℝ) ≤ (R : ℝ) + 1 := by
      exact_mod_cast card_shellFinset_le rR R
    linarith
  calc ∑ J ∈ shellFinset rR R, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2
      ≤ ∑ _J ∈ shellFinset rR R, (4 : ℝ) / ((R : ℝ) ^ 2 * ((R : ℝ) - u) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = ((shellFinset rR R).card : ℝ) * (4 / ((R : ℝ) ^ 2 * ((R : ℝ) - u) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (R : ℝ)) * (4 / ((R : ℝ) ^ 2 * ((R : ℝ) - u) ^ 2)) := by
        gcongr
    _ = 8 / ((R : ℝ) * ((R : ℝ) - u) ^ 2) := by
        field_simp [hRpos.ne']; ring
    _ ≤ 8 / ((R : ℝ) - u) ^ 2 := by
        have hpos : 0 < ((R : ℝ) - u) ^ 2 := by
          have : 0 < |(R : ℝ) - u| := by linarith
          simpa [sq_abs] using sq_pos_of_pos this
        gcongr
        nlinarith

/-- Finite partial sum bound over shells `1 ≤ R < M`: bounded uniformly by `76`. -/
lemma lattice_shell_finset_sum_le (rR u : ℝ) (M : ℕ) :
    ∑ R ∈ Finset.Ico 1 M,
      ∑ J ∈ shellFinset rR R, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2 ≤ 76 := by
  let Snear := (Finset.Ico 1 M).filter fun R : ℕ => |(R : ℝ) - u| ≤ 2
  let Shi := (Finset.Ico 1 M).filter fun R : ℕ => u + 2 < (R : ℝ)
  let Slo := (Finset.Ico 1 M).filter fun R : ℕ => (R : ℝ) < u - 2
  have hpart : Finset.Ico 1 M = Snear ∪ (Shi ∪ Slo) := by
    ext R
    simp only [Snear, Shi, Slo, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hR
      rcases le_or_gt |(R : ℝ) - u| 2 with h | h
      · left; exact ⟨hR, h⟩
      · right
        rcases lt_abs.mp h with h1 | h1
        · left; exact ⟨hR, by linarith⟩
        · right; exact ⟨hR, by linarith⟩
    · rintro (⟨hR, _⟩ | ⟨hR, _⟩ | ⟨hR, _⟩) <;> exact hR
  have hd1 : Disjoint Snear (Shi ∪ Slo) := by
    rw [Finset.disjoint_left]
    intro R h1 h2
    have hle := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with hhi | hlo
    · have := (Finset.mem_filter.mp hhi).2
      have := (abs_le.mp hle).2; linarith
    · have := (Finset.mem_filter.mp hlo).2
      have := (abs_le.mp hle).1; linarith
  have hd2 : Disjoint Shi Slo :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  -- 1. Near shells: cardinality ≤ 5, each ≤ 12
  have hnear_card : Snear.card ≤ 5 := by
    by_cases hne : Snear.Nonempty
    · let R0 := Snear.min' hne
      have hR0 : R0 ∈ Snear := Finset.min'_mem _ hne
      have hsub : Snear ⊆ Finset.Icc R0 (R0 + 4) := by
        intro R hR
        rw [Finset.mem_Icc]
        refine ⟨Finset.min'_le _ _ hR, ?_⟩
        have h1 := abs_le.mp (Finset.mem_filter.mp hR0).2
        have h2 := abs_le.mp (Finset.mem_filter.mp hR).2
        have hdiff : (R : ℝ) ≤ (R0 : ℝ) + 4 := by linarith
        have hnat : R ≤ R0 + 4 := by exact_mod_cast hdiff
        exact hnat
      calc Snear.card ≤ (Finset.Icc R0 (R0 + 4)).card := Finset.card_le_card hsub
        _ = 5 := by rw [Nat.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  have hnear_sum : ∑ R ∈ Snear,
      ∑ J ∈ shellFinset rR R, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2 ≤ 60 := by
    calc ∑ R ∈ Snear, ∑ J ∈ shellFinset rR R, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2
        ≤ ∑ _R ∈ Snear, (12 : ℝ) :=
          Finset.sum_le_sum fun R hR =>
            shell_sum_le_twelve (Finset.mem_Ico.mp (Finset.mem_filter.mp hR).1).1 u
      _ = (Snear.card : ℝ) * 12 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * 12 := by gcongr; exact_mod_cast hnear_card
      _ = 60 := by norm_num
  -- 2. High far shells: ≤ 8
  have hhi_sum : ∑ R ∈ Shi,
      ∑ J ∈ shellFinset rR R, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2 ≤ 8 := by
    by_cases hne : Shi.Nonempty
    · let R0 := Shi.min' hne
      have hR0 : R0 ∈ Shi := Finset.min'_mem _ hne
      have hR0_gt : u + 2 < (R0 : ℝ) := (Finset.mem_filter.mp hR0).2
      have hterm : ∀ R ∈ Shi,
          ∑ J ∈ shellFinset rR R, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2 ≤
            8 * ((1 : ℝ) / (((R - R0 : ℕ) : ℝ) + 2) ^ 2) := by
        intro R hR
        have hR1 : 1 ≤ R := (Finset.mem_Ico.mp (Finset.mem_filter.mp hR).1).1
        have hRgt : u + 2 < (R : ℝ) := (Finset.mem_filter.mp hR).2
        have hfar : 2 < |(R : ℝ) - u| := by rw [abs_of_pos (by linarith)]; linarith
        have h1 := far_shell_sum_le (rR := rR) hR1 hfar
        have hge : R0 ≤ R := Finset.min'_le _ _ hR
        have hdiff : ((R - R0 : ℕ) : ℝ) + 2 ≤ (R : ℝ) - u := by
          rw [Nat.cast_sub hge]; linarith
        have h2 : 8 / ((R : ℝ) - u) ^ 2 ≤ 8 / (((R - R0 : ℕ) : ℝ) + 2) ^ 2 := by
          gcongr
        exact h1.trans (by linarith [show 8 / (((R - R0 : ℕ) : ℝ) + 2) ^ 2 =
          8 * ((1 : ℝ) / (((R - R0 : ℕ) : ℝ) + 2) ^ 2) by ring])
      have hinj : Set.InjOn (fun R : ℕ => R - R0) (Shi : Set ℕ) := by
        intro a ha b hb heq
        dsimp only at heq
        have ha' : R0 ≤ a := Finset.min'_le _ _ ha
        have hb' : R0 ≤ b := Finset.min'_le _ _ hb
        omega
      let N := Shi.sup id + 1
      have hsub : Shi.image (fun R : ℕ => R - R0) ⊆ Finset.range N := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨R, hR, rfl⟩
        rw [Finset.mem_range]
        have hle : R ≤ Shi.sup id := Finset.le_sup (f := id) hR
        omega
      have himg_eq : ∑ k ∈ Shi.image (fun R : ℕ => R - R0), (1 : ℝ) / ((k : ℝ) + 2) ^ 2 =
          ∑ R ∈ Shi, (1 : ℝ) / (((R - R0 : ℕ) : ℝ) + 2) ^ 2 :=
        Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2) ^ 2) hinj
      calc ∑ R ∈ Shi, ∑ J ∈ shellFinset rR R, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2
          ≤ ∑ R ∈ Shi, 8 * ((1 : ℝ) / (((R - R0 : ℕ) : ℝ) + 2) ^ 2) := Finset.sum_le_sum hterm
        _ = 8 * ∑ R ∈ Shi, (1 : ℝ) / (((R - R0 : ℕ) : ℝ) + 2) ^ 2 := by rw [← Finset.mul_sum]
        _ = 8 * ∑ k ∈ Shi.image (fun R : ℕ => R - R0), (1 : ℝ) / ((k : ℝ) + 2) ^ 2 := by
            rw [himg_eq]
        _ ≤ 8 * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
              (by norm_num)
        _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left (sum_inv_add_two_sq_le N) (by norm_num)
        _ = 8 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num
  -- 3. Low far shells: ≤ 8
  have hlo_sum : ∑ R ∈ Slo,
      ∑ J ∈ shellFinset rR R, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2 ≤ 8 := by
    by_cases hne : Slo.Nonempty
    · let R1 := Slo.max' hne
      have hR1 : R1 ∈ Slo := Finset.max'_mem _ hne
      have hR1_lt : (R1 : ℝ) < u - 2 := (Finset.mem_filter.mp hR1).2
      have hterm : ∀ R ∈ Slo,
          ∑ J ∈ shellFinset rR R, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2 ≤
            8 * ((1 : ℝ) / (((R1 - R : ℕ) : ℝ) + 2) ^ 2) := by
        intro R hR
        have hRge1 : 1 ≤ R := (Finset.mem_Ico.mp (Finset.mem_filter.mp hR).1).1
        have hRlt : (R : ℝ) < u - 2 := (Finset.mem_filter.mp hR).2
        have hfar : 2 < |(R : ℝ) - u| := by rw [abs_of_neg (by linarith)]; linarith
        have h1 := far_shell_sum_le (rR := rR) hRge1 hfar
        have hle : R ≤ R1 := Finset.le_max' _ _ hR
        have hdiff : ((R1 - R : ℕ) : ℝ) + 2 ≤ u - (R : ℝ) := by
          rw [Nat.cast_sub hle]; linarith
        have hsq : (((R1 - R : ℕ) : ℝ) + 2) ^ 2 ≤ ((R : ℝ) - u) ^ 2 := by
          have : ((R : ℝ) - u) ^ 2 = (u - (R : ℝ)) ^ 2 := by ring
          rw [this]; gcongr
        have h2 : 8 / ((R : ℝ) - u) ^ 2 ≤ 8 / (((R1 - R : ℕ) : ℝ) + 2) ^ 2 := by
          gcongr
        exact h1.trans (by linarith [show 8 / (((R1 - R : ℕ) : ℝ) + 2) ^ 2 =
          8 * ((1 : ℝ) / (((R1 - R : ℕ) : ℝ) + 2) ^ 2) by ring])
      have hinj : Set.InjOn (fun R : ℕ => R1 - R) (Slo : Set ℕ) := by
        intro a ha b hb heq
        dsimp only at heq
        have ha' : a ≤ R1 := Finset.le_max' _ _ ha
        have hb' : b ≤ R1 := Finset.le_max' _ _ hb
        omega
      have hsub : Slo.image (fun R : ℕ => R1 - R) ⊆ Finset.range (R1 + 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨R, _, rfl⟩
        rw [Finset.mem_range]; omega
      have himg_eq : ∑ k ∈ Slo.image (fun R : ℕ => R1 - R), (1 : ℝ) / ((k : ℝ) + 2) ^ 2 =
          ∑ R ∈ Slo, (1 : ℝ) / (((R1 - R : ℕ) : ℝ) + 2) ^ 2 :=
        Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2) ^ 2) hinj
      calc ∑ R ∈ Slo, ∑ J ∈ shellFinset rR R, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2
          ≤ ∑ R ∈ Slo, 8 * ((1 : ℝ) / (((R1 - R : ℕ) : ℝ) + 2) ^ 2) := Finset.sum_le_sum hterm
        _ = 8 * ∑ R ∈ Slo, (1 : ℝ) / (((R1 - R : ℕ) : ℝ) + 2) ^ 2 := by rw [← Finset.mul_sum]
        _ = 8 * ∑ k ∈ Slo.image (fun R : ℕ => R1 - R), (1 : ℝ) / ((k : ℝ) + 2) ^ 2 := by
            rw [himg_eq]
        _ ≤ 8 * ∑ k ∈ Finset.range (R1 + 1), (1 : ℝ) / ((k : ℝ) + 2) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
              (by norm_num)
        _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left (sum_inv_add_two_sq_le (R1 + 1)) (by norm_num)
        _ = 8 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num
  linarith

/-- **Uniform shell lattice sum inequality (`spinnotes:L0b`(1))**:
uniformly for all `rR, u : ℝ`,
`∑' R : ℕ, (if 1 ≤ R then ∑ J ∈ shellFinset rR R, ENNReal.ofReal (1 / (1 + R |r_{L,J} - u|)^2) else 0) ≤ 76`. -/
theorem lattice_shell_tsum_le (rR u : ℝ) :
    (∑' R : ℕ, if 1 ≤ R then
        ∑ J ∈ shellFinset rR R, ENNReal.ofReal (1 / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2)
      else 0) ≤ 76 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  have hconv : ∑ R ∈ Finset.range N,
      (if 1 ≤ R then
        ∑ J ∈ shellFinset rR R, ENNReal.ofReal (1 / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2)
      else 0) =
      ENNReal.ofReal (∑ R ∈ Finset.Ico 1 N,
        ∑ J ∈ shellFinset rR R, (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun R _ => Finset.sum_nonneg fun J _ => by positivity)]
    have hsplit : Finset.range N = (if 0 < N then {0} else ∅) ∪ Finset.Ico 1 N := by
      ext R; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      split_ifs with h0
      · simp; omega
      · simp; omega
    rw [hsplit, Finset.sum_union]
    · have hzero : ∑ R ∈ (if 0 < N then ({0} : Finset ℕ) else ∅),
          (if 1 ≤ R then
            ∑ J ∈ shellFinset rR R, ENNReal.ofReal (1 / (1 + (R : ℝ) * |rLJ rR J - u|) ^ 2)
          else 0) = 0 := by
        split_ifs <;> simp
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun R hR => ?_
      rw [ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_Ico.mp hR).1 h),
        ENNReal.ofReal_sum_of_nonneg (fun J _ => by positivity)]
    · rw [Finset.disjoint_left]
      intro R h1 h2
      rw [Finset.mem_Ico] at h2
      split_ifs at h1
      · simp at h1; omega
      · simp at h1
  rw [hconv]
  have h76 : (76 : ENNReal) = ENNReal.ofReal 76 := by norm_num
  rw [h76]
  exact ENNReal.ofReal_le_ofReal (lattice_shell_finset_sum_le rR u N)

/-! ### Axiom check -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lattice_shell_tsum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lattice_shell_tsum_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
