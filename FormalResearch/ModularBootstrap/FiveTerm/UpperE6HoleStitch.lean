module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6StitchTilde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HoleGlue
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HoleInst
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HoleSize
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HoleAux
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6VsPhase
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6FInt

/-!
# FIVE-U package E6, step S8 (D2-D4): the stitched sum and the hole against the Euler product

`hole_stitch` instantiates `hole_glue` (`s = χ̃`, `w = (η♯ xj1)²`, an arbitrary relative width correction `θ` with `1 + θ ≥ 0`
on the window, `M = j = ⌊c/log c⌋`) and `stitch_chiTilde`.  The pair weights of the window are `w (1 + θ)`; the cost of `θ`
is the explicit term `C ∑ w|θ|/(χ̃'(n)² m²)` of `hole_glue`.
For `c` large, `x > ξ_*` in the cell `n ≥ N_split` of `χ̃`, `cos 2πς ≠ 1`, `c/log c ≤ k₀ - 1` and `k₀ + L + 1 ≤ n`
(`L = (n-1)/2`) (the integrability of `F = realLogT x ∘ χ̃` on `[k₀ - 1/2, ∞)` is proved inside, `integrableOn_F`):

`|2 (∑_{k=k₀}^{n+L} F_k + ∑'_m F(n+L+1+m)) - 2 ∫_{k₀-1/2}^∞ F + ∑_{m ≤ j} (log(1 + w_{n+m}/(χ̃_{n+m} - x)²) + ...) + log(1 + w_n/(χ̃_n - x)²)
   - (log 2 + log(cosh(2π √W) - cos 2πς))| ≤ K log c / c`,

`W = w_n/χ̃'(n)²`, `ς = (χ̃_n - x)/χ̃'(n)`.  Class: proved.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb UpperDesign UpperE1

/-- The pair weight `w_a = (η♯_a xj1_a)²` of the comparison comb at the (real) index `a`. -/
noncomputable def cmbW (P : UpperParams) (c a : ℝ) : ℝ := (etaSharp P c a * xj1 P.toCutoffParams c a) ^ 2

/-- The pair-weight sum of the hole with relative width corrections `θ`:
`∑_{m=1}^{M} (log(1 + w_{n+m}(1+θ_{n+m})/(χ̃_{n+m}-x)²) + log(1 + w_{n-m}(1+θ_{n-m})/(χ̃_{n-m}-x)²))
 + log(1 + w_n/(χ̃_n - x)²)`. -/
noncomputable def holePair (P : UpperParams) (c x : ℝ) (n M : ℕ) (θ : ℝ → ℝ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 M,
      (Real.log (1 + cmbW P c ((n : ℝ) + m) * (1 + θ ((n : ℝ) + m)) /
          (chiTilde P.toCutoffParams c ((n : ℝ) + m) - x) ^ 2) +
        Real.log (1 + cmbW P c ((n : ℝ) - m) * (1 + θ ((n : ℝ) - m)) /
          (chiTilde P.toCutoffParams c ((n : ℝ) - m) - x) ^ 2))) +
    Real.log (1 + cmbW P c n / (chiTilde P.toCutoffParams c n - x) ^ 2)

/-- The cost of the width corrections: `∑_{m=1}^{M} (w_{n+m}|θ_{n+m}| + w_{n-m}|θ_{n-m}|)/(χ̃'(n)² m²)`. -/
noncomputable def thetaCost (P : UpperParams) (c : ℝ) (n M : ℕ) (θ : ℝ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, (cmbW P c ((n : ℝ) + m) * |θ ((n : ℝ) + m)| + cmbW P c ((n : ℝ) - m) * |θ ((n : ℝ) - m)|) /
    (deriv (chiTilde P.toCutoffParams c) n ^ 2 * (m : ℝ) ^ 2)

/-- The Euler-product value `log 2 + log(cosh(2π√W) - cos 2πς)`, `W = w_n/χ̃'(n)²`, `ς = (χ̃_n - x)/χ̃'(n)`. -/
noncomputable def holeEuler (P : UpperParams) (c x : ℝ) (n : ℕ) : ℝ :=
  Real.log 2 + Real.log (Real.cosh (2 * π * Real.sqrt (cmbW P c n / deriv (chiTilde P.toCutoffParams c) n ^ 2)) -
    Real.cos (2 * π * ((chiTilde P.toCutoffParams c n - x) / deriv (chiTilde P.toCutoffParams c) n)))


/-- The pair weight `w_a^{(D)} = (η♯_a^{(D)} xj1_a^{(D)})²` of the comparison comb. -/
noncomputable def cmbWOf (D : OuterStrip.OuterTipDatum) (P : UpperParams) (c a : ℝ) : ℝ :=
  (etaSharpOf D P c a * xj1Of D.toOuterStripDatum P.toCutoffParams c a) ^ 2

/-- The pair-weight sum of the hole with relative width corrections `θ` over `D`. -/
noncomputable def holePairOf (D : OuterStrip.OuterTipDatum) (P : UpperParams) (c x : ℝ) (n M : ℕ) (θ : ℝ → ℝ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 M,
      (Real.log (1 + cmbWOf D P c ((n : ℝ) + m) * (1 + θ ((n : ℝ) + m)) /
          (chiTildeOf D P.toCutoffParams c ((n : ℝ) + m) - x) ^ 2) +
        Real.log (1 + cmbWOf D P c ((n : ℝ) - m) * (1 + θ ((n : ℝ) - m)) /
          (chiTildeOf D P.toCutoffParams c ((n : ℝ) - m) - x) ^ 2))) +
    Real.log (1 + cmbWOf D P c n / (chiTildeOf D P.toCutoffParams c n - x) ^ 2)

/-- The cost of the width corrections over `D`. -/
noncomputable def thetaCostOf (D : OuterStrip.OuterTipDatum) (P : UpperParams) (c : ℝ) (n M : ℕ) (θ : ℝ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M,
    (cmbWOf D P c ((n : ℝ) + m) * |θ ((n : ℝ) + m)| + cmbWOf D P c ((n : ℝ) - m) * |θ ((n : ℝ) - m)|) /
    (deriv (chiTildeOf D P.toCutoffParams c) n ^ 2 * (m : ℝ) ^ 2)

/-- The Euler-product value over `D`. -/
noncomputable def holeEulerOf (D : OuterStrip.OuterTipDatum) (P : UpperParams) (c x : ℝ) (n : ℕ) : ℝ :=
  Real.log 2 + Real.log (Real.cosh (2 * π * Real.sqrt (cmbWOf D P c n / deriv (chiTildeOf D P.toCutoffParams c) n ^ 2)) -
    Real.cos (2 * π * ((chiTildeOf D P.toCutoffParams c n - x) / deriv (chiTildeOf D P.toCutoffParams c) n)))

lemma cmbWOf_virasoro (P : UpperParams) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    cmbWOf OuterStrip.virasoroOuterTipDatum P c a = cmbW P c a := by
  unfold cmbWOf cmbW
  rw [etaSharpOf_virasoro P hc]
  rfl

lemma holePairOf_virasoro (P : UpperParams) {c : ℝ} (hc : 0 < c) (x : ℝ) (n M : ℕ) (θ : ℝ → ℝ) :
    holePairOf OuterStrip.virasoroOuterTipDatum P c x n M θ = holePair P c x n M θ := by
  unfold holePairOf holePair
  simp only [cmbWOf_virasoro P hc, chiTildeOf_virasoro_pos P.toCutoffParams hc]

lemma thetaCostOf_virasoro (P : UpperParams) {c : ℝ} (hc : 0 < c) (n M : ℕ) (θ : ℝ → ℝ) :
    thetaCostOf OuterStrip.virasoroOuterTipDatum P c n M θ = thetaCost P c n M θ := by
  unfold thetaCostOf thetaCost
  simp only [cmbWOf_virasoro P hc, chiTildeOf_virasoro_fun P.toCutoffParams hc]

lemma holeEulerOf_virasoro (P : UpperParams) {c : ℝ} (hc : 0 < c) (x : ℝ) (n : ℕ) :
    holeEulerOf OuterStrip.virasoroOuterTipDatum P c x n = holeEuler P c x n := by
  unfold holeEulerOf holeEuler
  simp only [cmbWOf_virasoro P hc, chiTildeOf_virasoro_fun P.toCutoffParams hc]

set_option maxHeartbeats 1000000 in
theorem hole_stitchOf (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ K Cθ : ℝ, 0 ≤ K ∧ 0 ≤ Cθ ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ θ : ℝ → ℝ, ∀ x : ℝ, xiStar < x → ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n →
      chiTildeOf D P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTildeOf D P.toCutoffParams c ((n : ℝ) + 1 / 2) →
      Real.cos (2 * π * ((chiTildeOf D P.toCutoffParams c n - x) / deriv (chiTildeOf D P.toCutoffParams c) n)) ≠ 1 →
      (∀ m ∈ Finset.Icc 1 ⌊c / Real.log c⌋₊, 0 ≤ 1 + θ ((n : ℝ) + m) ∧ 0 ≤ 1 + θ ((n : ℝ) - m)) →
      ∀ k0 : ℕ, 2 ≤ k0 → c / Real.log c ≤ (k0 : ℝ) - 1 → k0 + (n - 1) / 2 + 1 ≤ n →
      IntegrableOn (fun t : ℝ => realLogT x (chiTildeOf D P.toCutoffParams c t)) (Ici ((k0 : ℝ) - 1 / 2)) ∧
      |2 * (∑ k ∈ Finset.Icc k0 (n + (n - 1) / 2), realLogT x (chiTildeOf D P.toCutoffParams c (k : ℝ)) +
            ∑' m : ℕ, realLogT x (chiTildeOf D P.toCutoffParams c (((n + (n - 1) / 2 + 1 : ℕ) : ℝ) + m))) -
          2 * (∫ t in Ioi ((k0 : ℝ) - 1 / 2), realLogT x (chiTildeOf D P.toCutoffParams c t)) +
        holePairOf D P c x n ⌊c / Real.log c⌋₊ θ - holeEulerOf D P c x n| ≤
        K * (Real.log c / c) + Cθ * thetaCostOf D P c n ⌊c / Real.log c⌋₊ θ := by
  obtain ⟨Ks, amin, c1s, hKs, hamin, hc1s, hstitch⟩ := stitch_chiTildeOf D P0 hν
  obtain ⟨C0, c1h, hC0, hc1h, hhyp⟩ := hole_hypsOf D P0 hν
  obtain ⟨Kh, Ch, n1, hKh, hCh, hglue⟩ := hole_glue (C0 := C0) (c0 := 16) hC0 (by norm_num)
  obtain ⟨A, c1z, hA, hc1z, hsize⟩ := s1_sizeOf D P0 hν
  obtain ⟨Cx, c1l, hCx, hc1l, hlog⟩ := tilde_log_derivOf D P0 hν
  obtain ⟨c1ft, hc1ft, hft⟩ := F_tail_integrableOf D P0
  have hν0 : 0 < P0.ν0 := P0.ν0_pos
  set Λ : ℝ := Real.log (max 1 (P0.ν0 / 2)) with hΛ
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (le_max_left _ _)
  set Z : ℝ := 2 / P0.ν0 * (2 + Λ) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set nlow : ℝ := max (max 6 (2 * amin)) (max n1 (max (C0 * (1 + Real.exp C0)) (Real.exp 1))) with hnlow
  refine ⟨2 * Ks + 2 * Ks * (2 + Z + A + A) + 2 * Ks * (2 / P0.ν0) + 24 + Kh * Z + Kh * (A ^ 2 + 2 * A / P0.ν0 + A) +
      Ch * 16 * (2 / P0.ν0) + 272, Ch, by positivity, hCh, fun P hP => ?_⟩
  subst hP
  obtain ⟨c1e, hc1e, heta⟩ := etaSharp_le P
  refine ⟨max (max (max c1s c1h) (max c1z c1e)) (max (max (max c1l c1ft) (2 / P.ν0)) (max (2 * nlow / P.ν0) (max (4 * 68 ^ 2 + 2)
      (max (Real.exp (8 / P.ν0)) (max (4 / P.ν0) 3))))),
    le_trans hc1s (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro c hc θ x hx n hnN hx1 hx2 hcos hθ k0 hk0 hk0c hk0n
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcs, hch⟩, hcz, hce⟩, ⟨⟨hcl, hcft⟩, hcN⟩, hcn, hc68, hcexp, hc4, hc3⟩ := hc
  set P0 := P.toCutoffParams with hP0
  have hc0 : 0 < c := by linarith
  have hc1 : 1 < c := by linarith
  have hlogc : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog0 : 0 < Real.log c := by linarith
  set T : ℝ := Real.log c / c with hT
  have hT0 : 0 ≤ T := by positivity
  have h1c : 1 / c ≤ T := div_le_div_of_nonneg_right hlogc hc0.le
  -- the cell index
  have hNge := nsplit_ge P0 hcN
  have hnn : P.ν0 * c / 2 ≤ (n : ℝ) := le_trans hNge.2 hnN
  have hnlow : nlow ≤ P.ν0 * c / 2 := by
    have := (div_le_iff₀ hν0).mp hcn
    linarith
  have hn6 : (6 : ℝ) ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hnlow.trans hnn)
  have hnamin : 2 * amin ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hnlow.trans hnn)
  have hnn1 : n1 ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hnlow.trans hnn)
  have hnC0 : C0 * (1 + Real.exp C0) ≤ (n : ℝ) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (hnlow.trans hnn)
  have hne : Real.exp 1 ≤ P.ν0 * c / 2 :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hnlow
  have hn0 : (0 : ℝ) < n := by linarith
  have hn6' : 6 ≤ n := by exact_mod_cast hn6
  -- the cutoff `j`
  set j : ℕ := ⌊c / Real.log c⌋₊ with hj
  have hcl68 : (68 : ℝ) ≤ c / Real.log c := div_log_ge_of (by norm_num) hc68
  have hj68 : (68 : ℝ) ≤ j := by
    have : 68 ≤ j := Nat.le_floor (by exact_mod_cast hcl68)
    exact_mod_cast this
  have hjle : (j : ℝ) ≤ c / Real.log c := Nat.floor_le (by positivity)
  have hj0 : (0 : ℝ) < j := by linarith
  have hj1 : 1 / (j : ℝ) ≤ 2 * T := by
    have := floor_inv_le (show 1 ≤ c / Real.log c by linarith)
    calc 1 / (j : ℝ) ≤ 2 / (c / Real.log c) := this
      _ = 2 * T := by rw [hT]; field_simp
  have hjn : (j : ℝ) + 1 / 2 ≤ n / 2 := by
    have h8 : 8 / P.ν0 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr hcexp
    have h1 : c / Real.log c ≤ P.ν0 * c / 8 := by
      rw [div_le_iff₀ hlog0]
      have : 8 ≤ Real.log c * P.ν0 := by rwa [div_le_iff₀ hν0] at h8
      nlinarith only [this, hc0]
    have h2 : 4 ≤ P.ν0 * c := by
      have := (div_le_iff₀ hν0).mp hc4
      linarith
    linarith
  have hjL : j ≤ (n - 1) / 2 := by
    have : j * 2 + 1 ≤ n := by exact_mod_cast (by linarith : (j : ℝ) * 2 + 1 ≤ n)
    omega
  -- hypotheses of `hole_glue` and `stitch_chiTildeOf D`
  obtain ⟨hscale, w, w1, w2, hw, hweq⟩ := hhyp P rfl c hch
  have hxi : ∀ a : ℝ, 1 ≤ a → xiStar < chiTildeOf D P0 c a := fun a ha => (hlog c hcl a ha).1
  have hs0 : ∀ a : ℝ, 1 ≤ a → 0 < chiTildeOf D P0 c a := fun a ha => lt_trans xiStar_pos (hxi a ha)
  obtain ⟨hxj0, hd1, hd2, hdA, hnA⟩ := hsize c hcz (n : ℝ) hnN
  set s1 : ℝ := deriv (chiTildeOf D P0 c) n with hs1
  have hs1pos : 0 < s1 := by linarith
  have hn1' : (1 : ℝ) ≤ n := by linarith
  obtain ⟨he0, he2⟩ := heta c hce (chiTildeOf D P0 c n) (hxi n hn1')
  set η : ℝ := etaSharpOf D P c n with hη
  have hη0 : 0 ≤ η := he0
  have hη2 : η ≤ 2 := he2
  have hw1 : ∀ a : ℝ, 1 ≤ a → w a = cmbWOf D P c a := fun a ha => hweq a ha
  have hWn : w n / s1 ^ 2 = cmbWOf D P c n / s1 ^ 2 := by rw [hw1 n hn1']
  have hW16 : w n / s1 ^ 2 ≤ 16 := by
    rw [hWn, div_le_iff₀ (by positivity)]
    have hxs : xj1Of D.toOuterStripDatum P0 c n ≤ 2 * s1 := by linarith
    have hx0 : 0 ≤ xj1Of D.toOuterStripDatum P0 c n := hxj0.le
    have : η * xj1Of D.toOuterStripDatum P0 c n ≤ 2 * (2 * s1) := mul_le_mul hη2 hxs hx0 (by norm_num)
    have h0 : 0 ≤ η * xj1Of D.toOuterStripDatum P0 c n := mul_nonneg hη0 hx0
    have := pow_le_pow_left₀ h0 this 2
    unfold cmbWOf
    nlinarith only [this]
  have hW0 : 0 ≤ w n / s1 ^ 2 := by rw [hWn]; unfold cmbWOf; positivity
  -- `ς`
  have hvs := fun a (ha : |a - (n : ℝ)| ≤ 1 / 2) => vs_offset hscale (show (2 : ℝ) ≤ n by linarith) ha
  have hv1 := hvs ((n : ℝ) + 1 / 2) (by rw [abs_le]; constructor <;> linarith)
  have hv2 := hvs ((n : ℝ) - 1 / 2) (by rw [abs_le]; constructor <;> linarith)
  have hCn : C0 * (1 + Real.exp C0) / (4 * n) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hnC0]
  have hv1' := abs_le.mp (hv1.trans hCn)
  have hv2' := abs_le.mp (hv2.trans hCn)
  set ς : ℝ := (chiTildeOf D P0 c n - x) / s1 with hς
  have hς1 : ς ≤ (chiTildeOf D P0 c n - chiTildeOf D P0 c ((n : ℝ) - 1 / 2)) / s1 :=
    div_le_div_of_nonneg_right (by linarith) hs1pos.le
  have hς2 : (chiTildeOf D P0 c n - chiTildeOf D P0 c ((n : ℝ) + 1 / 2)) / s1 ≤ ς :=
    div_le_div_of_nonneg_right (by linarith) hs1pos.le
  have hςsq : ς ^ 2 ≤ 1 := by nlinarith only [hς1, hς2, hv1'.1, hv1'.2, hv2'.1, hv2'.2]
  have hu : (ς ^ 2 + w n / s1 ^ 2) / (j : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hj0]; nlinarith only [hςsq, hW16, hj68]
  have hglue' := hglue (chiTildeOf D P0 c) (deriv (chiTildeOf D P0 c)) (deriv (deriv (chiTildeOf D P0 c)))
    (deriv (deriv (deriv (chiTildeOf D P0 c)))) w w1 w2 θ hscale hw hs0 n j x (w n / s1 ^ 2) hx.le hnn1
    (by exact_mod_cast (by linarith : (3 : ℝ) ≤ j)) hjn hx1 hx2 le_rfl hW16 hθ hcos hu
  obtain ⟨hhole, hg⟩ := hglue'
  have hF : IntegrableOn (fun t : ℝ => realLogT x (chiTildeOf D P0 c t)) (Ici ((k0 : ℝ) - 1 / 2)) := by
    have hj1r : (1 : ℝ) ≤ j := by linarith
    have hkj : (k0 : ℝ) + j + 1 ≤ n := by
      have : k0 + j + 1 ≤ n := by omega
      exact_mod_cast this
    have hk0r : (2 : ℝ) ≤ k0 := by exact_mod_cast hk0
    have hmono := s_strictMono hscale
    refine integrableOn_F hscale hs0 (lt_trans xiStar_pos hx) (p := (n : ℝ) - j - 1 / 2) (q := (n : ℝ) + j + 1 / 2)
      (b := (Nsplit P0 c : ℝ) * 2) (by linarith) (by linarith) (by linarith) ?_ ?_ hhole
      (hft c hcft x _ le_rfl (by linarith [hNge.1]))
    · refine lt_of_lt_of_le (hmono (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith))
        (by linarith : (n : ℝ) - j - 1 / 2 < (n : ℝ) - 1 / 2)) hx1
    · exact lt_of_le_of_lt hx2 (hmono (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith))
        (by linarith : (n : ℝ) + 1 / 2 < (n : ℝ) + j + 1 / 2))
  have hst := hstitch c hcs x hx n hn6' hnamin hx1 hx2 j k0 (by exact_mod_cast (by linarith : (1 : ℝ) ≤ j))
    hjL hk0 hk0n hF
  -- identification of the pair sum and the Euler value
  have hsn : chiTildeOf D P0 c n - x ≠ 0 := by
    intro h
    apply hcos
    show Real.cos (2 * π * ς) = 1
    rw [hς, h, zero_div]; simp
  have hPh : (∑ m ∈ Finset.Icc 1 j,
        (Real.log (1 + w ((n : ℝ) + m) * (1 + θ ((n : ℝ) + m)) / (chiTildeOf D P0 c ((n : ℝ) + m) - x) ^ 2) +
          Real.log (1 + w ((n : ℝ) - m) * (1 + θ ((n : ℝ) - m)) / (chiTildeOf D P0 c ((n : ℝ) - m) - x) ^ 2))) +
      Real.log (1 + w n / s1 ^ 2 / ς ^ 2) = holePairOf D P c x n j θ := by
    unfold holePairOf
    rw [← hP0]
    have e1 : ∀ m ∈ Finset.Icc 1 j,
        (Real.log (1 + w ((n : ℝ) + m) * (1 + θ ((n : ℝ) + m)) / (chiTildeOf D P0 c ((n : ℝ) + m) - x) ^ 2) +
          Real.log (1 + w ((n : ℝ) - m) * (1 + θ ((n : ℝ) - m)) / (chiTildeOf D P0 c ((n : ℝ) - m) - x) ^ 2)) =
        (Real.log (1 + cmbWOf D P c ((n : ℝ) + m) * (1 + θ ((n : ℝ) + m)) / (chiTildeOf D P0 c ((n : ℝ) + m) - x) ^ 2) +
          Real.log (1 + cmbWOf D P c ((n : ℝ) - m) * (1 + θ ((n : ℝ) - m)) / (chiTildeOf D P0 c ((n : ℝ) - m) - x) ^ 2)) := by
      intro m hm
      have hm' := Finset.mem_Icc.mp hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm'.1
      have hmj : (m : ℝ) ≤ j := by exact_mod_cast hm'.2
      rw [hw1 _ (by linarith), hw1 _ (by linarith)]
    rw [Finset.sum_congr rfl e1, hw1 n hn1']
    congr 2
    rw [hς]
    field_simp
  have hTh : (∑ m ∈ Finset.Icc 1 j,
      (w ((n : ℝ) + m) * |θ ((n : ℝ) + m)| + w ((n : ℝ) - m) * |θ ((n : ℝ) - m)|) /
        (s1 ^ 2 * (m : ℝ) ^ 2)) = thetaCostOf D P c n j θ := by
    unfold thetaCostOf
    rw [← hP0]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm' := Finset.mem_Icc.mp hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm'.1
    have hmj : (m : ℝ) ≤ j := by exact_mod_cast hm'.2
    rw [hw1 _ (by linarith), hw1 _ (by linarith)]
  have hR : Real.log 2 + Real.log (Real.cosh (2 * π * Real.sqrt (w n / s1 ^ 2)) - Real.cos (2 * π * ς)) =
      holeEulerOf D P c x n := by
    unfold holeEulerOf
    rw [← hP0, hw1 n hn1']
  rw [← hs1] at hg
  rw [hPh, hR, hTh] at hg
  -- numerical bounds
  have b1 : 1 / ((k0 : ℝ) - 1) ≤ T := by
    have hpos : 0 < c / Real.log c := by positivity
    calc 1 / ((k0 : ℝ) - 1) ≤ 1 / (c / Real.log c) := one_div_le_one_div_of_le hpos hk0c
      _ = T := by rw [hT]; field_simp
  have b2 : (1 + Real.log n) / n ≤ Z * T := by
    have hm0 : 0 < P.ν0 * c / 2 := by positivity
    refine le_trans (log_div_anti hne hnn) ?_
    have hlm : Real.log (P.ν0 * c / 2) ≤ Λ + Real.log c := by
      rw [← Real.log_mul (by positivity) hc0.ne']
      refine Real.log_le_log hm0 ?_
      have : P.ν0 / 2 ≤ max 1 (P.ν0 / 2) := le_max_right _ _
      nlinarith only [this, hc0]
    have e : (1 + Real.log (P.ν0 * c / 2)) / (P.ν0 * c / 2) = 2 / P.ν0 * ((1 + Real.log (P.ν0 * c / 2)) / c) := by
      field_simp
    rw [e, hZ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hT, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hc0.le
    nlinarith only [hlm, hlogc, hΛ0]
  have b3 : (n : ℝ) * s1 ^ 2 ≤ A * T := by
    refine le_trans hnA ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h1c hA
  have b4 : s1 ≤ A * T := by
    refine le_trans hdA ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h1c hA
  have hs1c : s1 ≤ A / c := hdA
  have b5 : (j : ℝ) * s1 ^ 2 ≤ A ^ 2 * T := by
    have h1 : s1 ^ 2 ≤ (A / c) ^ 2 := pow_le_pow_left₀ hs1pos.le hs1c 2
    have h2 : (j : ℝ) * s1 ^ 2 ≤ c / Real.log c * (A / c) ^ 2 :=
      mul_le_mul hjle h1 (sq_nonneg _) (by positivity)
    have h3 : c / Real.log c * (A / c) ^ 2 = A ^ 2 * (1 / c) * (1 / Real.log c) := by field_simp
    have h4 : A ^ 2 * (1 / c) * (1 / Real.log c) ≤ A ^ 2 * (1 / c) * 1 :=
      mul_le_mul_of_nonneg_left (by rw [div_le_one hlog0]; exact hlogc) (by positivity)
    have h5 : A ^ 2 * (1 / c) ≤ A ^ 2 * T := mul_le_mul_of_nonneg_left h1c (by positivity)
    linarith
  have b8 : 1 / (n : ℝ) ≤ 2 / P.ν0 * T := by
    have : 1 / (n : ℝ) ≤ 1 / (P.ν0 * c / 2) := one_div_le_one_div_of_le (by positivity) hnn
    refine le_trans this ?_
    have e : 1 / (P.ν0 * c / 2) = 2 / P.ν0 * (1 / c) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h1c (by positivity)
  have b6 : (j : ℝ) * s1 / n ≤ 2 * A / P.ν0 * T := by
    have h1 : (j : ℝ) * s1 ≤ c / Real.log c * (A / c) := mul_le_mul hjle hs1c hs1pos.le (by positivity)
    have h2 : c / Real.log c * (A / c) = A * (1 / Real.log c) := by field_simp
    have h3 : A * (1 / Real.log c) ≤ A := by
      have : 1 / Real.log c ≤ 1 := by rw [div_le_one hlog0]; exact hlogc
      nlinarith only [this, hA]
    have h4 : (j : ℝ) * s1 ≤ A := by linarith
    calc (j : ℝ) * s1 / n = (j : ℝ) * s1 * (1 / n) := by ring
      _ ≤ A * (2 / P.ν0 * T) := mul_le_mul h4 b8 (by positivity) hA
      _ = 2 * A / P.ν0 * T := by ring
  have b9 : (ς ^ 2 + w n / s1 ^ 2) / (j : ℝ) ≤ 17 * (2 * T) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul (by linarith) hj1 (by positivity) (by norm_num)
  have b10 : Ch * (w n / s1 ^ 2) / n ≤ Ch * 16 * (2 / P.ν0 * T) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hW16 hCh) b8 (by positivity) (by positivity)
  have p1 : Ks / ((k0 : ℝ) - 1) ≤ Ks * T := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left b1 hKs
  have p2 : Ks * (1 / (j : ℝ) + (1 + Real.log n) / n + n * s1 ^ 2 + s1) ≤
      Ks * (2 * T + Z * T + A * T + A * T) :=
    mul_le_mul_of_nonneg_left (by linarith) hKs
  have p3 : Ks / n ≤ Ks * (2 / P.ν0 * T) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left b8 hKs
  have q1 : Kh * ((1 + Real.log n) / n) ≤ Kh * (Z * T) := mul_le_mul_of_nonneg_left b2 hKh
  have q2 : Kh * ((j : ℝ) * s1 ^ 2 + (j : ℝ) * s1 / n + s1) ≤ Kh * (A ^ 2 * T + 2 * A / P.ν0 * T + A * T) :=
    mul_le_mul_of_nonneg_left (by linarith) hKh
  have q3 : 12 / (j : ℝ) ≤ 24 * T := by
    rw [div_eq_mul_one_div]; linarith only [hj1]
  refine ⟨hF, ?_⟩
  have hst' := abs_le.mp hst
  have hg' := abs_le.mp hg
  rw [abs_le]
  constructor <;> linarith only [hst'.1, hst'.2, hg'.1, hg'.2, b9, b10, p1, p2, p3, q1, q2, q3]

theorem hole_stitch (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ K Cθ : ℝ, 0 ≤ K ∧ 0 ≤ Cθ ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ θ : ℝ → ℝ, ∀ x : ℝ, xiStar < x → ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n →
      chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
      Real.cos (2 * π * ((chiTilde P.toCutoffParams c n - x) / deriv (chiTilde P.toCutoffParams c) n)) ≠ 1 →
      (∀ m ∈ Finset.Icc 1 ⌊c / Real.log c⌋₊, 0 ≤ 1 + θ ((n : ℝ) + m) ∧ 0 ≤ 1 + θ ((n : ℝ) - m)) →
      ∀ k0 : ℕ, 2 ≤ k0 → c / Real.log c ≤ (k0 : ℝ) - 1 → k0 + (n - 1) / 2 + 1 ≤ n →
      IntegrableOn (fun t : ℝ => realLogT x (chiTilde P.toCutoffParams c t)) (Ici ((k0 : ℝ) - 1 / 2)) ∧
      |2 * (∑ k ∈ Finset.Icc k0 (n + (n - 1) / 2), realLogT x (chiTilde P.toCutoffParams c (k : ℝ)) +
            ∑' m : ℕ, realLogT x (chiTilde P.toCutoffParams c (((n + (n - 1) / 2 + 1 : ℕ) : ℝ) + m))) -
          2 * (∫ t in Ioi ((k0 : ℝ) - 1 / 2), realLogT x (chiTilde P.toCutoffParams c t)) +
        holePair P c x n ⌊c / Real.log c⌋₊ θ - holeEuler P c x n| ≤
        K * (Real.log c / c) + Cθ * thetaCost P c n ⌊c / Real.log c⌋₊ θ := by
  obtain ⟨K, Cθ, hK, hCθ, h⟩ := hole_stitchOf OuterStrip.virasoroOuterTipDatum P0 hν
  refine ⟨K, Cθ, hK, hCθ, fun P hP => ?_⟩
  obtain ⟨c1, hc1, hc⟩ := h P hP
  refine ⟨c1, hc1, fun c hcc θ x hx n hnN hx1 hx2 hcos hθ k0 hk0 hk0c hk0n => ?_⟩
  have hc0 : 0 < c := by linarith
  have hfun := chiTildeOf_virasoro_fun P.toCutoffParams hc0
  have h1 := hc c hcc θ x hx n hnN (by simpa only [hfun] using hx1) (by simpa only [hfun] using hx2)
    (by simpa only [hfun] using hcos) hθ k0 hk0 hk0c hk0n
  rw [hfun, holePairOf_virasoro P hc0, holeEulerOf_virasoro P hc0, thetaCostOf_virasoro P hc0] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.hole_stitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hole_stitch

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
