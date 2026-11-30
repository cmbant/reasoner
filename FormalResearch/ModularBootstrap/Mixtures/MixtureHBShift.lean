module

public import FormalResearch.ModularBootstrap.Mixtures.RebaseAnalysis
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBThreshold

/-!
# Rebase shift estimates for prescribed Hermite-Biehler sites (`pmix:rebase` (b))

The analytic half of the rebase transfer of `pmix:rigidity`(c) and `int:hb-reserve` to positive finite mixtures
(`positive_mixtures.tex`, Lemma PM.1 (b) and the proof of Theorem PM.12): for `n' = n - 12 r`, `r ≥ 0` fixed,
the level times `levelTime A n = ξ̄ n + A n^{1/3}` satisfy `levelTime A n' = levelTime A n - 12 ξ̄ r + O(n^{-2/3})`
(`rebase_b`), so a bounded offset stays bounded and an `o(n^{1/3})` offset stays `o(n'^{1/3})`.

* `levelTime_rebase_bdd`, `levelTime_rebase_small`: `|levelTime A (c - 12 r) - levelTime A c|` is bounded, hence
  eventually `≤ θ c^{1/3}` for every `θ > 0`.
* `levelTime_shift_cmp`: for `A < B`, eventually `levelTime A c ≤ levelTime B (c - 12 r)` and
  `levelTime A (c - 12 r) ≤ levelTime B c`.
* `siteTransfer`: an `ε/4 c^{1/3}`-accurate site is `ε (c - 12 r)^{1/3}`-accurate for the shifted level.
* `HBSiteFamily.rebase`: the family `s' c' z = s (c' + 12 r) z` of prescribed sites of the rebased charge
  (`HBSiteFamily.rebase_s_sub`: `s' (c - 12 r) = s c`).
* `eventually_shift`, `eventually_of_add_nat`: pulling eventual statements back along `c ↦ c - δ`, `j ↦ j + N`.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.TwoLevel
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Rigidity
  FormalResearch.SignUncertainty

/-- `c ↦ c - δ` tends to `+∞`. -/
lemma tendsto_sub_const_atTop (δ : ℝ) : Tendsto (fun c : ℝ => c - δ) atTop atTop := by
  have := tendsto_atTop_add_const_right atTop (-δ) (tendsto_id (α := ℝ))
  simpa only [id, sub_eq_add_neg] using this

/-- `c ↦ c + δ` tends to `+∞`. -/
lemma tendsto_add_const_atTop' (δ : ℝ) : Tendsto (fun c : ℝ => c + δ) atTop atTop := by
  have := tendsto_atTop_add_const_right atTop δ (tendsto_id (α := ℝ))
  simpa only [id] using this

/-- An eventual statement for the shifted charge `c' + δ` is an eventual statement. -/
lemma eventually_shift {Q : ℝ → Prop} (δ : ℝ) (h : ∀ᶠ c' : ℝ in atTop, Q (c' + δ)) :
    ∀ᶠ c : ℝ in atTop, Q c := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨N + δ, fun c hc => ?_⟩
  have := hN (c - δ) (by linarith)
  simpa using this

/-- An eventual statement for the shifted index `j + N` is an eventual statement. -/
lemma eventually_of_add_nat {P : ℕ → Prop} (N : ℕ) (h : ∀ᶠ j : ℕ in atTop, P (j + N)) :
    ∀ᶠ j : ℕ in atTop, P j := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨K + N, fun j hj => ?_⟩
  have := hK (j - N) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

/-- `c^{1/3} ≤ 2 (c - δ)^{1/3}` for `0 < c`, `2δ ≤ c`. -/
lemma rpow_third_le_two_mul {c δ : ℝ} (hc : 0 < c) (h2 : 2 * δ ≤ c) :
    c ^ ((1 : ℝ) / 3) ≤ 2 * (c - δ) ^ ((1 : ℝ) / 3) := by
  have hcd : 0 < c - δ := by linarith
  set p : ℝ := c ^ ((1 : ℝ) / 3) with hp
  set q : ℝ := (c - δ) ^ ((1 : ℝ) / 3) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hcd _
  have hp3 : p ^ 3 = c := by rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hq3 : q ^ 3 = c - δ := by rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hcd.le]; norm_num
  by_contra h
  push Not at h
  have h3 : (2 * q) ^ 3 < p ^ 3 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
  rw [mul_pow, hp3, hq3] at h3
  nlinarith

/-- `|levelTime A (c - 12 r) - levelTime A c|` is bounded for large `c`. -/
lemma levelTime_rebase_bdd (A : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ K : ℝ, ∀ᶠ c : ℝ in atTop, |levelTime A (c - 12 * r) - levelTime A c| ≤ K := by
  obtain ⟨C, n₀, hC, hn₀, hb⟩ := rebase_b (-A / cStar) hr
  have hcs := cStar_pos
  refine ⟨|12 * xiBar * r| + C, ?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have h := hb n hn
  have e : cStar * (-A / cStar) = -A := by field_simp
  have n1 : 1 ≤ n := hn₀.trans hn
  have hle : n ^ (-((2 : ℝ) / 3)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos n1 (by norm_num)
  have hCn : C * n ^ (-((2 : ℝ) / 3)) ≤ C := by nlinarith
  rw [e] at h
  have h1 := abs_le.1 h
  have h2 := le_abs_self (12 * xiBar * r)
  have h3 := neg_abs_le (12 * xiBar * r)
  unfold levelTime
  rw [abs_le]
  constructor <;> nlinarith

/-- The bound of `levelTime_rebase_bdd` is eventually `≤ θ c^{1/3}`. -/
lemma levelTime_rebase_small (A : ℝ) {r : ℝ} (hr : 0 ≤ r) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ c : ℝ in atTop, |levelTime A (c - 12 * r) - levelTime A c| ≤ θ * c ^ ((1 : ℝ) / 3) := by
  obtain ⟨K, hK⟩ := levelTime_rebase_bdd A hr
  have hlim : Tendsto (fun c : ℝ => c ^ ((1 : ℝ) / 3)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [hK, hlim.eventually_ge_atTop (K / θ)] with c h1 h2
  refine h1.trans ?_
  rwa [div_le_iff₀ hθ, mul_comm] at h2

/-- For `A < B`, eventually `levelTime A c ≤ levelTime B (c - 12 r)` and `levelTime A (c - 12 r) ≤ levelTime B c`. -/
lemma levelTime_shift_cmp {A B : ℝ} (hAB : A < B) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ c : ℝ in atTop, levelTime A c ≤ levelTime B (c - 12 * r) ∧
      levelTime A (c - 12 * r) ≤ levelTime B c := by
  obtain ⟨K, hK⟩ := levelTime_rebase_bdd B hr
  have hlim : Tendsto (fun c : ℝ => c ^ ((1 : ℝ) / 3)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hba : 0 < B - A := by linarith
  filter_upwards [hK, hlim.eventually_ge_atTop (K / (B - A)),
    (hlim.comp (tendsto_sub_const_atTop (12 * r))).eventually_ge_atTop (K / (B - A))] with c h1 h2 h3
  have e2 : K ≤ (B - A) * c ^ ((1 : ℝ) / 3) := by
    rwa [div_le_iff₀ hba, mul_comm] at h2
  have e3 : K ≤ (B - A) * (c - 12 * r) ^ ((1 : ℝ) / 3) := by
    have : K / (B - A) ≤ (c - 12 * r) ^ ((1 : ℝ) / 3) := h3
    rwa [div_le_iff₀ hba, mul_comm] at this
  have s1 := levelTime_sub B A c
  have s2 := levelTime_sub B A (c - 12 * r)
  have h1' := abs_le.1 h1
  constructor <;> nlinarith [h1'.1, h1'.2]

/-- A site accurate to `(ε/4) c^{1/3}` for the level `A` is accurate to `ε (c - 12 r)^{1/3}` for the shifted level. -/
lemma siteTransfer (A : ℝ) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in atTop, ∀ x : ℝ, |x - levelTime A c| ≤ ε / 4 * c ^ ((1 : ℝ) / 3) →
      |x - levelTime A (c - 12 * r)| ≤ ε * (c - 12 * r) ^ ((1 : ℝ) / 3) := by
  filter_upwards [levelTime_rebase_small A hr (show 0 < ε / 4 by positivity),
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * (12 * r))] with c h1 h2 h3 x hx
  have h4 := rpow_third_le_two_mul h2 h3
  have e : x - levelTime A (c - 12 * r) = (x - levelTime A c) - (levelTime A (c - 12 * r) - levelTime A c) := by
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  nlinarith [h1, hx, h4]

/-- Prescribed sites of the rebased charge `c' = c - 12 r`: `s' c' z = s (c' + 12 r) z`. -/
noncomputable def _root_.FormalResearch.ModularBootstrap.Mixtures.HBSiteFamily.rebase {D : ShellHBData}
    (F : HBSiteFamily D) {r : ℝ} (hr : 0 ≤ r) : HBSiteFamily D where
  s c' z := F.s (c' + 12 * r) z
  s_asymp z hz hzt ε hε := by
    have h1 := F.s_asymp z hz hzt (ε / 4) (by positivity)
    have h2 := siteTransfer (-cStar * z) hr hε
    filter_upwards [(tendsto_add_const_atTop' (12 * r)).eventually (h1.and h2)] with c' ⟨hA, hB⟩
    have := hB _ hA
    have e : c' + 12 * r - 12 * r = c' := by ring
    rwa [e] at this

lemma HBSiteFamily.rebase_s_sub {D : ShellHBData} (F : HBSiteFamily D) {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    (F.rebase hr).s (c - 12 * r) = F.s c := by
  funext z
  show F.s (c - 12 * r + 12 * r) z = F.s c z
  rw [sub_add_cancel]

end FormalResearch.ModularBootstrap.Mixtures
