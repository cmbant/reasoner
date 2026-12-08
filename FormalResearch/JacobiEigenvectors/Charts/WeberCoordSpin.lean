module

public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulk

/-!
# M0 sanity instance: the spin chain (`G_h = 1`, `B_h = 0`, `L = 1`)

Checks that all standing hypotheses of `exists_bulk_weber_coord` (`Charts/WeberCoordBulk.lean`) are
satisfied by the spin-chain family `G_h = 1`, `B_h = 0`, `L = 1` (`T(u; X) = 1 - X^2 - (2 u - 1)^2`),
both on a collision-free bulk block `[1/4, 1/2]` and on a bulk block `[-1/2, 1/2]` containing the
hard-edge collision `X = B_0(0) = 0`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

/-- The M0 spin-chain symbol family: `L = 1`, `G_h = 1`, `B_h = 0`, `G_0 = 1`, `B_0 = 0`. -/
def spinFamily : SymbolFamily Unit where
  L := 1
  L_pos := zero_lt_one
  Gh := fun _ _ _ => 1
  Bh := fun _ _ _ => 0
  G := fun j _ _ => if j = 0 then 1 else 0
  B := fun _ _ _ => 0

private lemma spin_L : spinFamily.L = 1 := rfl

private lemma spin_E0 (u : ℝ) : E0 spinFamily.L (spinFamily.G 0 ()) u = u * (1 - u) := by
  simp [E0, spinFamily]

private lemma spin_Tfun (X u : ℝ) :
    Tfun spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) X u = 1 - X ^ 2 - (2 * u - 1) ^ 2 := by
  unfold Tfun
  rw [spin_E0]
  simp only [spinFamily, sub_zero]
  ring

private lemma spin_fPlus (u : ℝ) :
    fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) u = 2 * Real.sqrt (u * (1 - u)) := by
  unfold fPlus
  rw [spin_E0]
  simp [spinFamily]

private lemma spin_fMinus (u : ℝ) :
    fMinus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) u = -(2 * Real.sqrt (u * (1 - u))) := by
  unfold fMinus
  rw [spin_E0]
  simp [spinFamily]

private lemma spin_fPlus_le_one (u : ℝ) :
    fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) u ≤ 1 := by
  rw [spin_fPlus]
  have h1 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have h2 : Real.sqrt (u * (1 - u)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
  linarith

private lemma spin_fPlus_half :
    fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) (1 / 2) = 1 := by
  rw [spin_fPlus]
  have h : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num

private lemma spin_bandHi : spinFamily.bandHi () = 1 := by
  unfold SymbolFamily.bandHi Xsp
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨1, 1 / 2, ⟨by norm_num, by rw [spin_L]; norm_num⟩, spin_fPlus_half⟩ ?_
    rintro _ ⟨u, _, rfl⟩; exact spin_fPlus_le_one u
  · refine le_csSup ?_ ⟨1 / 2, ⟨by norm_num, by rw [spin_L]; norm_num⟩, spin_fPlus_half⟩
    exact ⟨1, by rintro _ ⟨u, _, rfl⟩; exact spin_fPlus_le_one u⟩

private lemma spin_bandLo : spinFamily.bandLo () = -1 := by
  unfold SymbolFamily.bandLo Xsm
  have hhalf : fMinus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) (1 / 2) = -1 := by
    rw [spin_fMinus]
    have h := spin_fPlus_half; rw [spin_fPlus] at h; linarith
  have hlb : ∀ u : ℝ, -1 ≤ fMinus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) u := by
    intro u
    have h := spin_fPlus_le_one u; rw [spin_fPlus] at h; rw [spin_fMinus]; linarith
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨-1, by rintro _ ⟨u, _, rfl⟩; exact hlb u⟩
      ⟨1 / 2, ⟨by norm_num, by rw [spin_L]; norm_num⟩, hhalf⟩
  · refine le_csInf ⟨-1, 1 / 2, ⟨by norm_num, by rw [spin_L]; norm_num⟩, hhalf⟩ ?_
    rintro _ ⟨u, _, rfl⟩; exact hlb u

private lemma spin_hasDerivAt_fPlus {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()))
      ((1 - 2 * u) / Real.sqrt (u * (1 - u))) u := by
  have hfun : fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) =
      fun t => 2 * Real.sqrt (t * (1 - t)) := by
    ext t; exact spin_fPlus t
  rw [hfun]
  have hp : 0 < u * (1 - u) := mul_pos hu0 (by linarith)
  have hpoly : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * u) u := by
    have h := (hasDerivAt_id' u).fun_mul ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u))
    refine h.congr_deriv ?_; ring
  have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (t * (1 - t)))
      ((1 - 2 * u) / (2 * Real.sqrt (u * (1 - u)))) u :=
    hpoly.sqrt hp.ne'
  have h2 := hsq.const_mul 2
  refine h2.congr_deriv ?_
  have hsne : Real.sqrt (u * (1 - u)) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp

private lemma spin_deriv2_fPlus_half :
    deriv (deriv (fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()))) (1 / 2) = -4 := by
  have hev : deriv (fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ())) =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun t => (1 - 2 * t) / Real.sqrt (t * (1 - t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)] with t ht
    exact (spin_hasDerivAt_fPlus ht.1 ht.2).deriv
  rw [hev.deriv_eq]
  have hnum : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) (1 / 2) := by
    have h := (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2)
    refine h.congr_deriv ?_; ring
  have hpoly : HasDerivAt (fun t : ℝ => t * (1 - t)) 0 (1 / 2) := by
    have h := (hasDerivAt_id (1 / 2 : ℝ)).fun_mul
      ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 / 2 : ℝ)))
    refine h.congr_deriv ?_; norm_num
  have hp : (1 / 2 : ℝ) * (1 - 1 / 2) ≠ 0 := by norm_num
  have hden : HasDerivAt (fun t : ℝ => Real.sqrt (t * (1 - t))) 0 (1 / 2) := by
    simpa using hpoly.sqrt hp
  have hsval : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    have h : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hq := hnum.fun_div hden (by rw [hsval]; norm_num)
  rw [hq.deriv, hsval]; norm_num

private lemma spin_deriv2_fMinus_half :
    deriv (deriv (fMinus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()))) (1 / 2) = 4 := by
  have hev1 : deriv (fMinus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ())) =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun t => -((1 - 2 * t) / Real.sqrt (t * (1 - t))) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)] with t ht
    have hfun : fMinus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) =
        fun s => -fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) s := by
      ext s; rw [spin_fMinus, spin_fPlus]
    rw [hfun]
    exact (spin_hasDerivAt_fPlus ht.1 ht.2).neg.deriv
  have hnum : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) (1 / 2) := by
    have h := (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2)
    refine h.congr_deriv ?_; ring
  have hpoly : HasDerivAt (fun t : ℝ => t * (1 - t)) 0 (1 / 2) := by
    have h := (hasDerivAt_id (1 / 2 : ℝ)).fun_mul
      ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 / 2 : ℝ)))
    refine h.congr_deriv ?_; norm_num
  have hden : HasDerivAt (fun t : ℝ => Real.sqrt (t * (1 - t))) 0 (1 / 2) := by
    simpa using hpoly.sqrt (by norm_num : (1 / 2 : ℝ) * (1 - 1 / 2) ≠ 0)
  have hsval : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    have h : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hq : HasDerivAt (fun t : ℝ => -((1 - 2 * t) / Real.sqrt (t * (1 - t))))
      (-((-2 * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) - (1 - 2 * (1 / 2)) * 0) /
        Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) ^ 2)) (1 / 2) :=
    (hnum.fun_div hden (by rw [hsval]; norm_num)).neg
  rw [hev1.deriv_eq, hq.deriv, hsval]; norm_num

private lemma spin_hypOn : HypOn spinFamily (univ : Set Unit) := by
  refine ⟨1, fun μ _ => ?_⟩
  rcases μ with ⟨⟩
  refine ⟨zero_lt_one, fun u _ => by simp [spinFamily], ?_, ?_, ?_⟩
  · intro X hlo hhi
    have hXlo : -1 < X := by rwa [show Xsm spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) = -1 from spin_bandLo] at hlo
    have hXhi : X < 1 := by rwa [show Xsp spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) = 1 from spin_bandHi] at hhi
    have h1X : 0 < 1 - X ^ 2 := by nlinarith
    have hsq_le : Real.sqrt (1 - X ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith⟩
    let a : ℝ := (1 - Real.sqrt (1 - X ^ 2)) / 2
    let b : ℝ := (1 + Real.sqrt (1 - X ^ 2)) / 2
    have hsq_pos : 0 < Real.sqrt (1 - X ^ 2) := Real.sqrt_pos.mpr h1X
    have ha0 : 0 ≤ a := by simp only [a]; linarith
    have hab : a ≤ b := by simp only [a, b]; linarith
    have hb1 : b ≤ spinFamily.L := by rw [spin_L]; simp only [b]; linarith
    have hset : Icc (0 : ℝ) spinFamily.L ∩ {u | 0 ≤ Tfun spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) X u} = Icc a b := by
      ext u
      simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, spin_Tfun]
      rw [spin_L]
      constructor
      · rintro ⟨_, hT⟩
        have habs : |2 * u - 1| ≤ Real.sqrt (1 - X ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
        rw [abs_le] at habs
        exact ⟨by simp only [a]; linarith, by simp only [b]; linarith⟩
      · rintro ⟨hua, hub⟩
        have habs : |2 * u - 1| ≤ Real.sqrt (1 - X ^ 2) :=
          abs_le.mpr ⟨by simp only [a] at hua; linarith, by simp only [b] at hub; linarith⟩
        have hsq_le' : (2 * u - 1) ^ 2 ≤ 1 - X ^ 2 := by
          have h1 : (2 * u - 1) ^ 2 = |2 * u - 1| ^ 2 := (sq_abs _).symm
          have h2 : |2 * u - 1| ^ 2 ≤ Real.sqrt (1 - X ^ 2) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [Real.sq_sqrt h1X.le] at h2; linarith
        exact ⟨⟨ha0.trans hua, hub.trans (by rw [← spin_L]; exact hb1)⟩, by linarith⟩
    have hderivT : ∀ u : ℝ, deriv (Tfun spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) X) u = 4 - 8 * u := by
      intro u
      have hfun : Tfun spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) X = fun t => 1 - X ^ 2 - (2 * t - 1) ^ 2 := by
        ext t; exact spin_Tfun X t
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 u := by
        have h := ((hasDerivAt_id u).const_mul 2).fun_sub (hasDerivAt_const u (1 : ℝ))
        refine h.congr_deriv ?_; ring
      have h2 := (hasDerivAt_const u (1 - X ^ 2)).fun_sub (h1.pow 2)
      refine h2.deriv.trans ?_; ring
    refine ⟨a, b, ha0, hab, hb1, hset, ?_, ?_, ?_, ?_⟩
    · intro _
      refine ⟨?_, ?_⟩
      · rw [spin_Tfun]; simp only [a]
        have h : 2 * ((1 - Real.sqrt (1 - X ^ 2)) / 2) - 1 = -Real.sqrt (1 - X ^ 2) := by ring
        rw [h, neg_sq, Real.sq_sqrt h1X.le]; ring
      · rw [hderivT]; simp only [a]; linarith
    · intro _
      refine ⟨?_, ?_⟩
      · rw [spin_Tfun]; simp only [b]
        have h : 2 * ((1 + Real.sqrt (1 - X ^ 2)) / 2) - 1 = Real.sqrt (1 - X ^ 2) := by ring
        rw [h, Real.sq_sqrt h1X.le]; ring
      · rw [hderivT]; simp only [b]; linarith
    · intro ha
      have hsq1 : Real.sqrt (1 - X ^ 2) = 1 := by simp only [a] at ha; linarith
      have hXsq : 1 - X ^ 2 = 1 := by
        have := congrArg (· ^ 2) hsq1
        rw [Real.sq_sqrt h1X.le] at this; linarith
      simp only [spinFamily]; nlinarith
    · intro hb
      rw [spin_L] at hb
      have hsq1 : Real.sqrt (1 - X ^ 2) = 1 := by simp only [b] at hb; linarith
      have hXsq : 1 - X ^ 2 = 1 := by
        have := congrArg (· ^ 2) hsq1
        rw [Real.sq_sqrt h1X.le] at this; linarith
      simp only [spinFamily]; nlinarith
  · refine ⟨1 / 2, by norm_num, by rw [spin_L]; norm_num, fun u hu => ?_, ?_⟩
    · rw [show Xsp spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) = 1 from spin_bandHi, spin_fPlus]
      rw [spin_L] at hu
      constructor
      · intro h
        have hsq : u * (1 - u) = 1 / 4 := by
          have h1 : Real.sqrt (u * (1 - u)) = 1 / 2 := by linarith
          have h2 := congrArg (· ^ 2) h1
          rw [Real.sq_sqrt (mul_nonneg hu.1 (by linarith [hu.2]))] at h2; linarith
        nlinarith
      · rintro rfl; rw [← spin_fPlus]; exact spin_fPlus_half
    · rw [spin_deriv2_fPlus_half]; norm_num
  · refine ⟨1 / 2, by norm_num, by rw [spin_L]; norm_num, fun u hu => ?_, ?_⟩
    · rw [show Xsm spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) = -1 from spin_bandLo, spin_fMinus]
      rw [spin_L] at hu
      constructor
      · intro h
        have hsq : u * (1 - u) = 1 / 4 := by
          have h1 : Real.sqrt (u * (1 - u)) = 1 / 2 := by linarith
          have h2 := congrArg (· ^ 2) h1
          rw [Real.sq_sqrt (mul_nonneg hu.1 (by linarith [hu.2]))] at h2; linarith
        nlinarith
      · rintro rfl; have h := spin_fPlus_half; rw [spin_fPlus] at h; linarith
    · rw [spin_deriv2_fMinus_half]; norm_num

private lemma iteratedDerivWithin_const_succ (c : ℝ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) spinFamily.L) :
    iteratedDerivWithin (k + 1) (fun _ : ℝ => c) (Icc (0 : ℝ) spinFamily.L) x = 0 := by
  induction k generalizing x with
  | zero =>
    rw [iteratedDerivWithin_one]
    exact (hasDerivWithinAt_const x _ c).derivWithin (uniqueDiffOn_Icc spinFamily.L_pos x hx)
  | succ m ih =>
    rw [iteratedDerivWithin_succ]
    have hcongr : EqOn (iteratedDerivWithin (m + 1) (fun _ : ℝ => c) (Icc (0 : ℝ) spinFamily.L))
        (fun _ => 0) (Icc (0 : ℝ) spinFamily.L) := fun y hy => ih hy
    rw [derivWithin_congr hcongr (ih hx)]
    exact (hasDerivWithinAt_const x _ (0 : ℝ)).derivWithin (uniqueDiffOn_Icc spinFamily.L_pos x hx)

private lemma spin_principalReg : PrincipalReg spinFamily (univ : Set Unit) 4 := by
  refine ⟨⟨fun _ _ => contDiffOn_const, fun i _ => ?_⟩, ⟨fun _ _ => contDiffOn_const, fun i _ => ?_⟩⟩
  · cases i with
    | zero =>
      simp only [iteratedDerivWithin_zero, spinFamily, ↓reduceIte]
      exact continuousOn_const
    | succ k =>
      have hconst : ∀ p : Unit × ℝ, p ∈ (univ : Set Unit) ×ˢ Icc (0 : ℝ) spinFamily.L →
          iteratedDerivWithin (k + 1) (spinFamily.G 0 p.1) (Icc 0 spinFamily.L) p.2 = 0 := by
        intro p hp
        change iteratedDerivWithin (k + 1) (fun _ : ℝ => (1 : ℝ)) (Icc 0 spinFamily.L) p.2 = 0
        exact iteratedDerivWithin_const_succ 1 k hp.2
      exact continuousOn_const.congr hconst
  · cases i with
    | zero =>
      simp only [iteratedDerivWithin_zero, spinFamily]
      exact continuousOn_const
    | succ k =>
      have hconst : ∀ p : Unit × ℝ, p ∈ (univ : Set Unit) ×ˢ Icc (0 : ℝ) spinFamily.L →
          iteratedDerivWithin (k + 1) (spinFamily.B 0 p.1) (Icc 0 spinFamily.L) p.2 = 0 := by
        intro p hp
        change iteratedDerivWithin (k + 1) (fun _ : ℝ => (0 : ℝ)) (Icc 0 spinFamily.L) p.2 = 0
        exact iteratedDerivWithin_const_succ 0 k hp.2
      exact continuousOn_const.congr hconst

private lemma spin_uMinus_uPlus {X : ℝ} (hXlo : -1 < X) (hXhi : X < 1) :
    spinFamily.uMinus () X = (1 - Real.sqrt (1 - X ^ 2)) / 2 ∧
      spinFamily.uPlus () X = (1 + Real.sqrt (1 - X ^ 2)) / 2 := by
  have h1X : 0 < 1 - X ^ 2 := by nlinarith
  have hsq_le : Real.sqrt (1 - X ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith⟩
  let a : ℝ := (1 - Real.sqrt (1 - X ^ 2)) / 2
  let b : ℝ := (1 + Real.sqrt (1 - X ^ 2)) / 2
  have ha0 : 0 ≤ a := by simp only [a]; linarith [Real.sqrt_nonneg (1 - X ^ 2)]
  have hab : a ≤ b := by simp only [a, b]; linarith [Real.sqrt_nonneg (1 - X ^ 2)]
  have hb1 : b ≤ 1 := by simp only [b]; linarith
  have hset : Icc (0 : ℝ) spinFamily.L ∩ {u | 0 ≤ Tfun spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) X u} = Icc a b := by
    ext u
    simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, spin_Tfun]
    rw [spin_L]
    constructor
    · rintro ⟨_, hT⟩
      have habs : |2 * u - 1| ≤ Real.sqrt (1 - X ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      rw [abs_le] at habs
      exact ⟨by simp only [a]; linarith, by simp only [b]; linarith⟩
    · rintro ⟨hua, hub⟩
      have habs : |2 * u - 1| ≤ Real.sqrt (1 - X ^ 2) :=
        abs_le.mpr ⟨by simp only [a] at hua; linarith, by simp only [b] at hub; linarith⟩
      have hsq_le' : (2 * u - 1) ^ 2 ≤ 1 - X ^ 2 := by
        have h1 : (2 * u - 1) ^ 2 = |2 * u - 1| ^ 2 := (sq_abs _).symm
        have h2 : |2 * u - 1| ^ 2 ≤ Real.sqrt (1 - X ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [Real.sq_sqrt h1X.le] at h2; linarith
      exact ⟨⟨ha0.trans hua, hub.trans hb1⟩, by linarith⟩
  unfold SymbolFamily.uMinus SymbolFamily.uPlus
  rw [hset, csInf_Icc hab, csSup_Icc hab]
  exact ⟨rfl, rfl⟩

/-- **M0 sanity instance (collision-free bulk block)**: for the spin chain `G_h = 1`, `B_h = 0`,
`L = 1` on `X ∈ [1/4, 1/2]` with `c' = 1/2`, `c = 5/8`, `σ = 1/8`, all hypotheses of
`exists_bulk_weber_coord` hold, yielding a global `C^3` Weber coordinate `bulkWeberY spinFamily`
discharging every coordinate field of `BulkWeberCore`. -/
theorem spinFamily_bulk_weber_coord :
    ∃ (cH CY M_Y : ℝ), 0 < cH ∧ 0 ≤ M_Y ∧
      (∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ u ∈ Icc (0 : ℝ) (5 / 8 + 1 / 8),
        4 * u - bulkWeberY spinFamily μ X u ^ 2 = (u - spinFamily.uMinus μ X) * bulkWeberHz spinFamily μ X u) ∧
      (∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ u ∈ Icc (0 : ℝ) (5 / 8 + 1 / 8),
        cH ≤ bulkWeberHz spinFamily μ X u) ∧
      (∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ u ∈ Icc (0 : ℝ) (spinFamily.uMinus μ X),
        (∫ v in u..(bulkWeberY spinFamily μ X u ^ 2 / 4), arccoshR (|bulkWeberY spinFamily μ X u| / (2 * Real.sqrt v))) =
          ∫ v in u..(spinFamily.uMinus μ X),
            arccoshR (SignType.sign (X - spinFamily.B 0 μ 0) * (X - spinFamily.B 0 μ v) /
              (2 * Real.sqrt (E0 spinFamily.L (spinFamily.G 0 μ) v)))) ∧
      (∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ u ∈ Icc (spinFamily.uMinus μ X) (5 / 8 + 1 / 8),
        (∫ t in (bulkWeberY spinFamily μ X u)..(2 * Real.sqrt u), Real.sqrt (u - t ^ 2 / 4)) =
          thetaL spinFamily.L (spinFamily.G 0 μ) (spinFamily.B 0 μ) X u) ∧
      (∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ u ∈ Icc (0 : ℝ) (5 / 8 + 1 / 8),
        |bulkWeberY spinFamily μ X u| ≤ CY) ∧
      ContinuousOn (fun q : (Unit × ℝ) × ℝ => bulkWeberY spinFamily q.1.1 q.1.2 q.2)
        (((univ : Set Unit) ×ˢ Icc (1 / 4 : ℝ) (1 / 2)) ×ˢ Icc (0 : ℝ) (5 / 8 + 1 / 8)) ∧
      (∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc (1 / 4 : ℝ) (1 / 2),
        ContDiffOn ℝ 3 (bulkWeberY spinFamily μ X) (Icc (0 : ℝ) (5 / 8 + 1 / 8))) ∧
      (∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ),
        ∀ u ∈ Icc (0 : ℝ) (5 / 8 + 1 / 8),
          |iteratedDerivWithin k (bulkWeberY spinFamily μ X) (Icc (0 : ℝ) (5 / 8 + 1 / 8)) u| ≤ M_Y) := by
  refine exists_bulk_weber_coord (F := spinFamily) (K := univ) (Jlo := 1 / 4) (Jhi := 1 / 2)
    (c' := 1 / 2) (c := 5 / 8) (σ := 1 / 8) isCompact_univ spin_hypOn spin_principalReg ?_ ?_ ?_
  · rintro ⟨⟩ _ X hX
    rw [spin_bandLo, spin_bandHi]; exact ⟨by linarith [hX.1], by linarith [hX.2]⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by rw [spin_L]; norm_num⟩
  · rintro ⟨⟩ _ X hX
    have ⟨hum, hup⟩ := spin_uMinus_uPlus (X := X) (by linarith [hX.1]) (by linarith [hX.2])
    have hsq_ge : (3 / 4 : ℝ) ≤ Real.sqrt (1 - X ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by nlinarith [hX.1, hX.2])]; nlinarith [hX.1, hX.2]
    rw [hum, hup]
    exact ⟨by linarith, by linarith⟩

/--
info: 'FormalResearch.JacobiEigenvectors.Charts.spinFamily_bulk_weber_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spinFamily_bulk_weber_coord

/-- **M0 sanity instance (through the hard-edge collision `X = B_0(0) = 0`)**: the exact same spin
chain on `X ∈ [-1/2, 1/2]` satisfies `exists_bulk_weber_coord` right through `X = 0`. -/
theorem spinFamily_bulk_weber_coord_collision :
    ∃ (cH CY M_Y : ℝ), 0 < cH ∧ 0 ≤ M_Y ∧
      (∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ u ∈ Icc (0 : ℝ) (5 / 8 + 1 / 8),
        4 * u - bulkWeberY spinFamily μ X u ^ 2 = (u - spinFamily.uMinus μ X) * bulkWeberHz spinFamily μ X u) ∧
      (∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ u ∈ Icc (0 : ℝ) (5 / 8 + 1 / 8),
        cH ≤ bulkWeberHz spinFamily μ X u) ∧
      (∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ u ∈ Icc (0 : ℝ) (spinFamily.uMinus μ X),
        (∫ v in u..(bulkWeberY spinFamily μ X u ^ 2 / 4), arccoshR (|bulkWeberY spinFamily μ X u| / (2 * Real.sqrt v))) =
          ∫ v in u..(spinFamily.uMinus μ X),
            arccoshR (SignType.sign (X - spinFamily.B 0 μ 0) * (X - spinFamily.B 0 μ v) /
              (2 * Real.sqrt (E0 spinFamily.L (spinFamily.G 0 μ) v)))) ∧
      (∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ u ∈ Icc (spinFamily.uMinus μ X) (5 / 8 + 1 / 8),
        (∫ t in (bulkWeberY spinFamily μ X u)..(2 * Real.sqrt u), Real.sqrt (u - t ^ 2 / 4)) =
          thetaL spinFamily.L (spinFamily.G 0 μ) (spinFamily.B 0 μ) X u) ∧
      (∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ u ∈ Icc (0 : ℝ) (5 / 8 + 1 / 8),
        |bulkWeberY spinFamily μ X u| ≤ CY) ∧
      ContinuousOn (fun q : (Unit × ℝ) × ℝ => bulkWeberY spinFamily q.1.1 q.1.2 q.2)
        (((univ : Set Unit) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) ×ˢ Icc (0 : ℝ) (5 / 8 + 1 / 8)) ∧
      (∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        ContDiffOn ℝ 3 (bulkWeberY spinFamily μ X) (Icc (0 : ℝ) (5 / 8 + 1 / 8))) ∧
      (∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ),
        ∀ u ∈ Icc (0 : ℝ) (5 / 8 + 1 / 8),
          |iteratedDerivWithin k (bulkWeberY spinFamily μ X) (Icc (0 : ℝ) (5 / 8 + 1 / 8)) u| ≤ M_Y) := by
  refine exists_bulk_weber_coord (F := spinFamily) (K := univ) (Jlo := -1 / 2) (Jhi := 1 / 2)
    (c' := 1 / 2) (c := 5 / 8) (σ := 1 / 8) isCompact_univ spin_hypOn spin_principalReg ?_ ?_ ?_
  · rintro ⟨⟩ _ X hX
    rw [spin_bandLo, spin_bandHi]; exact ⟨by linarith [hX.1], by linarith [hX.2]⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by rw [spin_L]; norm_num⟩
  · rintro ⟨⟩ _ X hX
    have ⟨hum, hup⟩ := spin_uMinus_uPlus (X := X) (by linarith [hX.1]) (by linarith [hX.2])
    have hsq_ge : (3 / 4 : ℝ) ≤ Real.sqrt (1 - X ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by nlinarith [hX.1, hX.2])]; nlinarith [hX.1, hX.2]
    rw [hum, hup]
    exact ⟨by linarith, by linarith⟩

/--
info: 'FormalResearch.JacobiEigenvectors.Charts.spinFamily_bulk_weber_coord_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spinFamily_bulk_weber_coord_collision

end FormalResearch.JacobiEigenvectors.Charts
