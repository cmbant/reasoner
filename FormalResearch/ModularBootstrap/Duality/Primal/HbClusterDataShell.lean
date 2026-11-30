module

public import FormalResearch.ModularBootstrap.Duality.Primal.HbClusters
public import FormalResearch.ModularBootstrap.FoldTip.DualMeasures
public import FormalResearch.ModularBootstrap.FoldTip.HankelChartCompactness

/-!
# `HbClusterData` for every strict Hermite–Biehler level (`dsl:hb-clusters` window datum)

For every `D : ShellHBData` (`N = P Ai + Q Ai'` with `Q + iP` Hermite–Biehler, `D.S` the top `m_0`
real zeros of `N`) and every `K ≥ |D.S|`, `shellHbClusterData D K` is the window datum
`HbClusterData (shellHBToHermiteBiehlerData D)` around the first `K` zeros `t_0 > ⋯ > t_{K-1}`
(`hbZeroEnum D`) of `N`, with weights `ω_k = hbQuadWeight D t_k`.  Proof ingredients: the zeros of `N`
are real and simple (`airyPQ_zero_im`, `hb_zero_weight_pos_all`), `G_N · ∏_{s ∈ S}(z - s) = ± N²`
(`ShellHBData.G_prod_eq`) gives the zero set and the orders `1` on `S`, `2` off `S` of `G_N`, and
`ShellHBData.S_top` shows that `S` is an initial segment of the zero enumeration.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.FixedWeight

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.FoldTip FormalResearch.Special FormalResearch.SignUncertainty

/-- Zeros of the shell extremal `G_N` are exactly the zeros of `N`. -/
lemma shell_G_eq_zero_iff (D : ShellHBData) (z : ℂ) :
    D.G z = 0 ↔ airyPQN D.P D.Q z = 0 := by
  have hprod := D.G_prod_eq z
  constructor
  · intro hz
    rw [hz, zero_mul] at hprod
    have he : (((-1 : ℝ) ^ D.S.card : ℝ) : ℂ) ≠ 0 := by
      push_cast; exact pow_ne_zero _ (by norm_num)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod.symm).resolve_left he)
  · intro hzN
    by_cases hzs : ∃ t ∈ D.S, z = (t : ℂ)
    · rcases hzs with ⟨t, ht, rfl⟩
      exact D.G_eq_zero_on_S t ht
    · have hne : at47_pr D.S z ≠ 0 := by
        unfold at47_pr
        rw [Finset.prod_ne_zero_iff]
        intro t ht h0
        exact hzs ⟨t, ht, sub_eq_zero.mp h0⟩
      rw [hzN, zero_pow two_ne_zero, mul_zero] at hprod
      exact (mul_eq_zero.mp hprod).resolve_right hne

/-- Analytic order of `normProfile D.G` at a real zero `x` of `N`: `1` on `D.S`, `2` elsewhere. -/
lemma shell_normProfile_orderNat (D : ShellHBData) {x : ℝ}
    (hx : airyPQN D.P D.Q (x : ℂ) = 0) :
    analyticOrderNatAt (normProfile D.G) (x : ℂ) = if x ∈ D.S then 1 else 2 := by
  have hGan : Differentiable ℂ D.G := D.G_diff
  have hm : (((profileMass D.G)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero D.G_l1_pos.ne')
  have hc_inv : AnalyticAt ℂ (fun _ : ℂ => (((profileMass D.G)⁻¹ : ℝ) : ℂ)) (x : ℂ) :=
    analyticAt_const
  have hnorm_ord : analyticOrderAt (normProfile D.G) (x : ℂ) = analyticOrderAt D.G (x : ℂ) := by
    have ha := analyticOrderAt_mul hc_inv (hGan.analyticAt _)
    have h0 := hc_inv.analyticOrderAt_eq_zero.mpr hm
    have heq : normProfile D.G = (fun _ : ℂ => (((profileMass D.G)⁻¹ : ℝ) : ℂ)) * D.G := by
      ext z; unfold normProfile; rfl
    rw [heq, ha, h0, zero_add]
  have hordG : analyticOrderAt D.G (x : ℂ) = if x ∈ D.S then (1 : ℕ∞) else 2 := by
    split_ifs with hS
    · exact (hGan.analyticAt _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        (D.G_eq_zero_on_S x hS) (D.G_deriv_ne_zero x hS)
    · have hN_an : AnalyticAt ℂ (airyPQN D.P D.Q) (x : ℂ) :=
        (differentiable_airyPQN D.P D.Q).analyticAt _
      have hN' : deriv (airyPQN D.P D.Q) (x : ℂ) ≠ 0 := by
        rw [deriv_airyPQN]
        intro h0
        exact (hb_zero_weight_pos_all D hx).2 (by rw [h0]; rfl)
      have hN_ord1 : analyticOrderAt (airyPQN D.P D.Q) (x : ℂ) = 1 :=
        hN_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hx hN'
      have hpr_ne : at47_pr D.S (x : ℂ) ≠ 0 := by
        unfold at47_pr
        rw [Finset.prod_ne_zero_iff]
        intro t ht h0
        have htx : t = x := Complex.ofReal_injective (sub_eq_zero.mp h0).symm
        exact hS (htx ▸ ht)
      have hprod_fn : D.G * at47_pr D.S =
          (fun _ : ℂ => (((-1 : ℝ) ^ D.S.card : ℝ) : ℂ)) * (airyPQN D.P D.Q ^ 2) :=
        funext D.G_prod_eq
      have hL := analyticOrderAt_mul (hGan.analyticAt (x : ℂ))
        ((at47_pr_differentiable D.S).analyticAt (x : ℂ))
      have hc_sign : AnalyticAt ℂ (fun _ : ℂ => (((-1 : ℝ) ^ D.S.card : ℝ) : ℂ)) (x : ℂ) :=
        analyticAt_const
      have hR := analyticOrderAt_mul hc_sign (hN_an.pow 2)
      have hpr_0 : analyticOrderAt (at47_pr D.S) (x : ℂ) = 0 :=
        ((at47_pr_differentiable D.S).analyticAt _).analyticOrderAt_eq_zero.mpr hpr_ne
      have he_ne : (((-1 : ℝ) ^ D.S.card : ℝ) : ℂ) ≠ 0 := by
        push_cast; exact pow_ne_zero _ (by norm_num)
      have he_0 : analyticOrderAt (fun _ => (((-1 : ℝ) ^ D.S.card : ℝ) : ℂ)) (x : ℂ) = 0 :=
        hc_sign.analyticOrderAt_eq_zero.mpr he_ne
      rw [← hprod_fn] at hR
      have hsq : analyticOrderAt (airyPQN D.P D.Q ^ 2) (x : ℂ) = 2 := by
        rw [analyticOrderAt_pow hN_an, hN_ord1]; norm_num
      have heq : analyticOrderAt D.G (x : ℂ) + 0 = 0 + 2 := by
        calc analyticOrderAt D.G (x : ℂ) + 0
            = analyticOrderAt D.G (x : ℂ) + analyticOrderAt (at47_pr D.S) (x : ℂ) := by rw [hpr_0]
          _ = analyticOrderAt (D.G * at47_pr D.S) (x : ℂ) := hL.symm
          _ = analyticOrderAt (fun _ => (((-1 : ℝ) ^ D.S.card : ℝ) : ℂ)) (x : ℂ) +
                analyticOrderAt (airyPQN D.P D.Q ^ 2) (x : ℂ) := hR
          _ = 0 + 2 := by rw [he_0, hsq]
      simpa using heq
  rw [show analyticOrderNatAt (normProfile D.G) (x : ℂ) =
      (analyticOrderAt (normProfile D.G) (x : ℂ)).toNat from rfl, hnorm_ord, hordG]
  split_ifs <;> rfl

/-- Zeros of the normalised profile are the zeros of `N`. -/
lemma shell_normProfile_eq_zero_iff (D : ShellHBData) (z : ℂ) :
    normProfile D.G z = 0 ↔ airyPQN D.P D.Q z = 0 := by
  have hm : (((profileMass D.G)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero D.G_l1_pos.ne')
  unfold normProfile
  rw [mul_eq_zero, or_iff_right hm]
  exact shell_G_eq_zero_iff D z

/-- Each `t_n` of the zero enumeration that lies in `D.S` has index below `|D.S|`; and the first
`|D.S|` zeros are exactly `D.S` (`S_top`). -/
lemma shell_hbZeroEnum_mem_S_iff (D : ShellHBData) (n : ℕ) :
    hbZeroEnum D n ∈ D.S ↔ D.tm ≤ hbZeroEnum D n := by
  constructor
  · exact D.tm_min _
  · intro h
    by_contra hn
    have hz : airyPQN D.P D.Q ((hbZeroEnum D n : ℝ) : ℂ) = 0 :=
      (nodeZero_iff D _).2 (((hbZeroEnum_spec D).2 _).2 ⟨n, rfl⟩)
    have := D.S_top _ hz hn D.tm D.tm_mem
    linarith

lemma shell_hbZeroEnum_index_lt_card (D : ShellHBData) {n : ℕ} (hn : hbZeroEnum D n ∈ D.S) :
    n < D.S.card := by
  have hanti := (hbZeroEnum_spec D).1
  have hsub : (Finset.range (n + 1)).image (hbZeroEnum D) ⊆ D.S := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [shell_hbZeroEnum_mem_S_iff]
    exact (D.tm_min _ hn).trans (hanti.antitone hjn)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hanti.injective, Finset.card_range] at hcard
  omega

/-- `HbClusterData` at an arbitrary strict Hermite–Biehler level `D`: window `(a, b)` around the
first `K ≥ |D.S|` zeros of `N`, with `t_K < a < t_{K-1}` and `t_0 < b`, and weights `hbQuadWeight D t_k`. -/
noncomputable def shellHbClusterData (D : ShellHBData) (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b) :
    HbClusterData (shellHBToHermiteBiehlerData D) where
  K := K
  hK := le_trans (Nat.succ_le_of_lt (Finset.card_pos.mpr D.S_nonempty)) hK
  z := fun k => hbZeroEnum D k.1
  hz_anti := fun _ _ hlt => (hbZeroEnum_spec D).1 hlt
  hz_zero := fun k => (shell_G_eq_zero_iff D _).2
    ((nodeZero_iff D _).2 (((hbZeroEnum_spec D).2 _).2 ⟨k.1, rfl⟩))
  a := a
  b := b
  ha := ha_hi
  hb := hb
  hzero_win := fun w hw => by
    change normProfile D.G w = 0 ↔ _
    rw [shell_normProfile_eq_zero_iff]
    constructor
    · intro h0
      have hre : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (airyPQ_zero_im D.hHB h0)
      have hx : airyPQN D.P D.Q ((w.re : ℝ) : ℂ) = 0 := hre ▸ h0
      obtain ⟨n, hn⟩ := ((hbZeroEnum_spec D).2 w.re).1 ((nodeZero_iff D _).1 hx)
      have hlt : n < K := by
        by_contra hge
        have hle : hbZeroEnum D K ≥ hbZeroEnum D n := (hbZeroEnum_spec D).1.antitone (not_lt.mp hge)
        linarith [hw.1, hn]
      exact ⟨⟨n, hlt⟩, by rw [hre, ← hn]⟩
    · rintro ⟨k, rfl⟩
      exact (nodeZero_iff D _).2 (((hbZeroEnum_spec D).2 _).2 ⟨k.1, rfl⟩)
  hord := fun k => by
    have hz : airyPQN D.P D.Q ((hbZeroEnum D k.1 : ℝ) : ℂ) = 0 :=
      (nodeZero_iff D _).2 (((hbZeroEnum_spec D).2 _).2 ⟨k.1, rfl⟩)
    exact shell_normProfile_orderNat D hz
  hS_sub := fun i hi => by
    have hz := D.S_zero hi
    obtain ⟨n, hn⟩ := ((hbZeroEnum_spec D).2 i).1 ((nodeZero_iff D i).1 hz)
    have hlt := shell_hbZeroEnum_index_lt_card D (n := n) (hn ▸ hi)
    exact ⟨⟨n, lt_of_lt_of_le hlt hK⟩, hn.symm⟩
  hS_top := fun k => shell_hbZeroEnum_mem_S_iff D k.1
  ω := fun k => hbQuadWeight D (hbZeroEnum D k.1)
  hω_pos := fun k => hbQuadWeight_pos D k.1

/-- info: 'FormalResearch.ModularBootstrap.FixedWeight.shellHbClusterData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shellHbClusterData

end FormalResearch.ModularBootstrap.FixedWeight
