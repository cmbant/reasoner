module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuWeightShift
public import FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexAlg

/-!
# Per-shift expansion of the complex Cardy kernel on compact subsets of `{Re b > 0}`
(`ctu:weight`, locally holomorphic clause, per-shift step)

For `0 ≤ r ≤ S`, `b` in a box `{m ≤ Re b, ‖b‖ ≤ M}` and `c ≥ c₀(w, S, m, M)`,
`K^{(w)}_{c/12 - r}(c b²/3) / ((2b)^{w-1} as(c L(b))) = e^{-4π r b} (1 + β(r, b)/c) + O(c⁻²)`,
uniformly in `r` and `b`; the complex Bessel input is `besselIC_two_term_sharp`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set Metric
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.Bessel FormalResearch.ModularBootstrap.WeightAxioms
  FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.ModularBootstrap.GeneralWeight FormalResearch.ModularBootstrap.FixedWeightTip
  FormalResearch.ModularBootstrap.FiveTerm.CtuWeightShift
  FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexAlg

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexShift

/-- The complex first-order shift coefficient
`β(r, b) = (6w-3) r - 12π r² b - 3(4(w-1)²-1)/(16π b)`. -/
noncomputable def betaC (w : ℕ) (r : ℝ) (b : ℂ) : ℂ :=
  (((6 * (w : ℝ) - 3) * r : ℝ) : ℂ) - 12 * (π : ℂ) * (r : ℂ) ^ 2 * b -
    3 * (4 * (((w - 1 : ℕ) : ℝ) : ℂ) ^ 2 - 1) / (16 * (π : ℂ) * b)

/-- `as(z) = e^z/√(2πz)` equals the leading term `besselOneTerm` for `Re z > 0`. -/
lemma besselAsC_eq {z : ℂ} (hz : 0 < z.re) : besselAsC z = besselOneTerm z := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hpi : (0 : ℝ) < 2 * π := by positivity
  unfold besselAsC besselOneTerm
  have h2 : (2 * (π : ℂ) * z) ≠ 0 := by
    have : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast hpi.ne'
    exact mul_ne_zero this hz0
  rw [Complex.cpow_def_of_ne_zero h2]
  have hlog : Complex.log (2 * (π : ℂ) * z) = (Real.log (2 * π) : ℂ) + Complex.log z := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring]
    exact Complex.log_ofReal_mul hpi hz0
  rw [hlog, add_mul, Complex.exp_add]
  have hsq : Complex.exp ((Real.log (2 * π) : ℂ) * (1 / 2 : ℂ)) = ((√(2 * π) : ℝ) : ℂ) := by
    rw [show (Real.log (2 * π) : ℂ) * (1 / 2 : ℂ) = (((1 / 2 : ℝ) * Real.log (2 * π) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpi]; ring_nf
  rw [hsq]
  have hs0 : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpi).ne'
  rw [show -(1 / 2 : ℂ) * Complex.log z = -(Complex.log z * (1 / 2 : ℂ)) by ring, Complex.exp_neg]
  field_simp

/-- Ratio of the leading terms at `rad z` and `z` for real `rad > 0`. -/
lemma besselOneTerm_ratio {rad : ℝ} (hrad : 0 < rad) {z : ℂ} (hz : z ≠ 0) :
    besselOneTerm ((rad : ℂ) * z) / besselOneTerm z =
      ((rad ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(1 - (rad : ℂ)) * z) := by
  unfold besselOneTerm
  rw [Complex.log_ofReal_mul hrad hz]
  have hrp : Complex.exp (-(1 / 2 : ℂ) * (Real.log rad : ℂ)) = ((rad ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show -(1 / 2 : ℂ) * (Real.log rad : ℂ) = ((-(1 / 2 : ℝ) * Real.log rad : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.rpow_def_of_pos hrad]
    congr 2; ring
  have hexp : Complex.exp ((rad : ℂ) * z) = Complex.exp z * Complex.exp (-(1 - (rad : ℂ)) * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hsplit : -(1 / 2 : ℂ) * ((Real.log rad : ℂ) + Complex.log z) =
      -(1 / 2 : ℂ) * (Real.log rad : ℂ) + -(1 / 2 : ℂ) * Complex.log z := by ring
  rw [hsplit, Complex.exp_add, hrp, hexp]
  have hs0 : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)).ne'
  have h1 := Complex.exp_ne_zero z
  have h2 := Complex.exp_ne_zero (-(1 / 2 : ℂ) * Complex.log z)
  field_simp

/-- Ratio bound for the two-term Bessel remainder. -/
lemma besselRatio_bound {Cp E Y t : ℝ} (hCp : 0 ≤ Cp) (ht : 0 < t) (hY : t ≤ Y) (hE : t ^ 2 / 2 ≤ E) :
    Cp * (E * Y ^ (-(5 : ℝ) / 2) + Y ^ (-(1 : ℝ) / 2)) / (E / (√(2 * π) * Y ^ (1 / 2 : ℝ))) ≤
      3 * √(2 * π) * Cp / t ^ 2 := by
  have hY0 : 0 < Y := ht.trans_le hY
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE
  set a : ℝ := Y ^ (1 / 2 : ℝ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hY0 _
  have h12 : Y ^ (-(1 : ℝ) / 2) = a⁻¹ := by
    rw [ha, ← Real.rpow_neg hY0.le]; congr 1; ring
  have h52 : Y ^ (-(5 : ℝ) / 2) = (Y ^ 2 * a)⁻¹ := by
    rw [ha, show -(5 : ℝ) / 2 = -(2 + 1 / 2) by ring, Real.rpow_neg hY0.le, Real.rpow_add hY0]
    congr 2; norm_num
  have hs : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have e1 : Cp * (E * Y ^ (-(5 : ℝ) / 2) + Y ^ (-(1 : ℝ) / 2)) / (E / (√(2 * π) * a)) =
      Cp * √(2 * π) * (1 / Y ^ 2 + 1 / E) := by
    rw [h12, h52]; field_simp
  rw [e1]
  have h1 : 1 / Y ^ 2 ≤ 1 / t ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ht.le hY 2)
  have h2 : 1 / E ≤ 2 / t ^ 2 := by
    rw [div_le_div_iff₀ hE0 (by positivity)]; nlinarith
  calc Cp * √(2 * π) * (1 / Y ^ 2 + 1 / E) ≤ Cp * √(2 * π) * (1 / t ^ 2 + 2 / t ^ 2) := by gcongr
    _ = 3 * √(2 * π) * Cp / t ^ 2 := by ring


set_option maxHeartbeats 1600000 in
/-- **Per-shift expansion of the complex Cardy kernel** on `{m ≤ Re b, ‖b‖ ≤ M}`, uniformly in `0 ≤ r ≤ S`:
`K^{(w)}_{c/12 - r}(c b²/3) / ((2b)^{w-1} as(c L(b))) = e^{-4π r b} (1 + β(r, b)/c) + O(c⁻²)`. -/
theorem kernelKC_shift_expansion (w : ℕ) (hw : 1 ≤ w) {S m M : ℝ} (hS : 0 ≤ S) (hm : 0 < m)
    (hM : 0 ≤ M) :
    ∃ c₀ D : ℝ, max 1 (24 * S) ≤ c₀ ∧ 0 ≤ D ∧
      ∀ {c : ℝ} {b : ℂ} {r : ℝ}, c₀ ≤ c → m ≤ b.re → ‖b‖ ≤ M → 0 ≤ r → r ≤ S →
        ‖kernelKC w ((c / 12 - r : ℝ) : ℂ) ((c : ℂ) * b ^ 2 / 3) /
            ((2 * b) ^ (w - 1) * besselAsC ((c : ℂ) * (2 * (π : ℂ) * b / 3))) -
          Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) * (1 + betaC w r b / (c : ℂ))‖ ≤ D / c ^ 2 := by
  set p : ℕ := w - 1 with hp
  obtain ⟨Cp, hCp_pos, hCp⟩ := besselIC_two_term_sharp p
  have hpi := Real.pi_pos
  let α : ℝ := (2 * (p : ℝ) + 1) / 4
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let κ : ℝ := 3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π)
  let ℓ : ℝ := 6 * (p : ℝ) + 3
  let μ : ℝ := π * m / 3
  have hμ : 0 < μ := by dsimp [μ]; positivity
  let KA : ℝ := α * (α + 1) * 2 ^ (α + 2) * (144 * S ^ 2)
  let KB : ℝ := (32 * π * S ^ 2 * M) ^ 2 + 512 * π / 3 * S ^ 3 * M
  let KC : ℝ := 3 * √(2 * π) * Cp / μ ^ 2 + 24 * |κ| * S / m
  let Ma : ℝ := ℓ * S
  let Mb : ℝ := 12 * π * S ^ 2 * M
  let Mc : ℝ := |κ| / m
  let c₀ : ℝ := max (max (max 1 (24 * S)) (54 / (π * m))) (32 * π * S ^ 2 * M)
  have hℓ : 0 ≤ ℓ := by dsimp [ℓ]; positivity
  have hKA : 0 ≤ KA := by dsimp [KA]; positivity
  have hKB : 0 ≤ KB := by dsimp [KB]; positivity
  have hKC : 0 ≤ KC := by dsimp [KC]; positivity
  have hMa : 0 ≤ Ma := by dsimp [Ma]; positivity
  have hMb : 0 ≤ Mb := by dsimp [Mb]; positivity
  have hMc : 0 ≤ Mc := by dsimp [Mc]; positivity
  refine ⟨c₀, assembleConst Ma Mb Mc KA KB KC, ?_, ?_, fun {c b r} hc hbre hbM hr_nn hr_le => ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · unfold assembleConst; positivity
  have hcm : max 1 (24 * S) ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcm
  have hcS : 24 * S ≤ c := (le_max_right _ _).trans hcm
  have hc54 : 54 / (π * m) ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcδ : 32 * π * S ^ 2 * M ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hcμ : 18 ≤ c * μ := by
    have : 54 ≤ c * (π * m) := (div_le_iff₀ (by positivity)).mp hc54
    dsimp [μ]; nlinarith
  have hbre0 : 0 < b.re := lt_of_lt_of_le hm hbre
  have hb_norm : m ≤ ‖b‖ := hbre.trans (Complex.re_le_norm b)
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb_norm; simp at hb_norm; linarith
  have hbn_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  -- real quantities
  let u : ℝ := 12 * r / c
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 / 2 := by dsimp [u]; rw [div_le_iff₀ hc0]; linarith
  let rad : ℝ := Real.sqrt (1 - u)
  have hrad_ge : 1 / 2 ≤ rad := by
    dsimp [rad]; rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hrad_le1 : rad ≤ 1 := by
    dsimp [rad]; exact Real.sqrt_le_one.mpr (by linarith)
  have hrad_pos : 0 < rad := by linarith
  have hrad_sq : rad ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  obtain ⟨hk0, hk1, hk2, hk3⟩ := kappa_bounds hu0 hu1
  change 0 ≤ 1 - rad - u / 2 at hk0
  change 1 - rad - u / 2 ≤ 2 * u ^ 2 / 9 at hk1
  change 0 ≤ (1 - rad - u / 2) - u ^ 2 / 8 at hk2
  change (1 - rad - u / 2) - u ^ 2 / 8 ≤ 4 * u ^ 3 / 27 at hk3
  -- complex quantities
  let z₀ : ℂ := (c : ℂ) * tipL b
  have hz₀_eq : z₀ = ((c * (2 * π / 3) : ℝ) : ℂ) * b := by
    dsimp [z₀]; unfold tipL; push_cast; ring
  have hz₀_re : z₀.re = c * (2 * π / 3) * b.re := by
    rw [hz₀_eq, Complex.re_ofReal_mul]
  have hz₀_norm : ‖z₀‖ = c * (2 * π / 3) * ‖b‖ := by
    rw [hz₀_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hz₀_repos : 0 < z₀.re := by rw [hz₀_re]; exact mul_pos (by positivity) hbre0
  have hz₀_ne : z₀ ≠ 0 := fun h => by rw [h] at hz₀_repos; simp at hz₀_repos
  have hz₀_form : (c : ℂ) * (2 * (π : ℂ) * b / 3) = z₀ := by
    dsimp [z₀]; unfold tipL; push_cast; ring
  rw [hz₀_form]
  let W : ℂ := (rad : ℂ) * z₀
  have hW_re : W.re = rad * z₀.re := by dsimp [W]; rw [Complex.re_ofReal_mul]
  have hW_norm : ‖W‖ = rad * ‖z₀‖ := by
    dsimp [W]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrad_pos.le]
  have hWre_ge : c * μ ≤ W.re := by
    rw [hW_re, hz₀_re]
    have : c * μ ≤ (1 / 2) * (c * (2 * π / 3) * m) := by dsimp [μ]; nlinarith
    calc c * μ ≤ (1 / 2) * (c * (2 * π / 3) * m) := this
      _ ≤ rad * (c * (2 * π / 3) * b.re) := by
          have : (1 / 2) * (c * (2 * π / 3) * m) ≤ (1 / 2) * (c * (2 * π / 3) * b.re) := by gcongr
          have h2 : (1 / 2) * (c * (2 * π / 3) * b.re) ≤ rad * (c * (2 * π / 3) * b.re) :=
            mul_le_mul_of_nonneg_right hrad_ge (by have := hbre0; positivity)
          linarith
  have hW_repos : 0 < W.re := by linarith
  have hWn_ge : c * μ ≤ ‖W‖ := hWre_ge.trans (Complex.re_le_norm W)
  have hW_ne : W ≠ 0 := fun h => by rw [h] at hW_repos; simp at hW_repos
  -- kernel as Bessel
  have hu1' : 12 * r / c ≤ 1 / 2 := hu1
  have hK_c := kernelKC_shift_eq_besselIC' w hw hc0 hu1' b
  dsimp only at hK_c
  rw [hK_c, besselAsC_eq hz₀_repos]
  have hOne_W_ne : besselOneTerm W ≠ 0 := by
    intro h
    have := norm_besselOneTerm hW_ne
    rw [h, norm_zero] at this
    have hpos : 0 < Real.exp W.re / (√(2 * π) * ‖W‖ ^ (1 / 2 : ℝ)) := by
      have : 0 < ‖W‖ := norm_pos_iff.mpr hW_ne
      positivity
    linarith
  have hOne_z_ne : besselOneTerm z₀ ≠ 0 := by
    have := norm_besselOneTerm hz₀_ne
    intro h; rw [h, norm_zero] at this
    have hpos : 0 < Real.exp z₀.re / (√(2 * π) * ‖z₀‖ ^ (1 / 2 : ℝ)) := by
      have : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
      positivity
    linarith
  have h2b : (2 * b) ^ p ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hb0)
  let A : ℂ := (((1 - u) ^ (-((2 * (p : ℝ) + 1) / 4)) : ℝ) : ℂ)
  let B : ℂ := Complex.exp (-(1 - (rad : ℂ)) * z₀)
  let C : ℂ := besselIC p W / besselOneTerm W
  have hA_eq : ((rad ^ (-(p : ℤ)) : ℝ) : ℂ) * ((rad ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = A := by
    have hrp1 : rad ^ (-(p : ℤ)) * rad ^ (-(1 / 2 : ℝ)) = rad ^ (-((p : ℝ) + 1 / 2)) := by
      rw [← Real.rpow_intCast rad (-(p : ℤ)), ← Real.rpow_add hrad_pos]
      congr 1; push_cast; ring
    rw [← Complex.ofReal_mul, hrp1]
    dsimp only [A]
    congr 1
    dsimp only [rad]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    congr 1; ring
  have hprod : ((2 * b) ^ p * ((rad ^ (-(p : ℤ)) : ℝ) : ℂ) * besselIC p W) /
      ((2 * b) ^ p * besselOneTerm z₀) = A * B * C := by
    rw [← hA_eq]
    have hratio := besselOneTerm_ratio hrad_pos hz₀_ne
    have hOW : besselOneTerm W = besselOneTerm z₀ * (((rad ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-(1 - (rad : ℂ)) * z₀)) := by
      have h1 := (div_eq_iff hOne_z_ne).mp hratio
      exact h1.trans (mul_comm _ _)
    dsimp only [B, C]
    have hX1 : ((rad ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos hrad_pos _).ne'
    have hX2 := Complex.exp_ne_zero (-(1 - (rad : ℂ)) * z₀)
    rw [hOW] at hOne_W_ne ⊢
    field_simp
  rw [hprod]
  let q : ℂ := Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b))
  let δ : ℝ := 1 / c
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; rw [div_le_one hc0]; exact hc1
  have hδc : δ * c = 1 := by dsimp [δ]; field_simp
  let aa : ℂ := ((ℓ * r / c : ℝ) : ℂ)
  let bb : ℂ := -(12 * (π : ℂ) * (r : ℂ) ^ 2 * b) / (c : ℂ)
  let cc : ℂ := -((κ : ℂ) / b) / (c : ℂ)
  have h6w : 6 * (w : ℝ) - 3 = ℓ := by
    have : (w : ℝ) = (p : ℝ) + 1 := by
      dsimp [p]; exact_mod_cast (Nat.sub_add_cancel hw).symm
    dsimp [ℓ]; linarith
  have hβ : betaC w r b / (c : ℂ) = aa + bb + cc := by
    unfold betaC
    rw [← hp, h6w]
    dsimp only [aa, bb, cc, κ]
    have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have hπc : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast
    field_simp
    ring
  rw [show Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) * (1 + betaC w r b / (c : ℂ)) =
      q * (1 + (aa + bb + cc)) by rw [hβ]]
  have hD : assembleConst Ma Mb Mc KA KB KC / c ^ 2 = assembleConst Ma Mb Mc KA KB KC * δ ^ 2 := by
    dsimp [δ]; field_simp
  rw [hD]
  -- the exponential `q`
  have hq4 : (4 * (π : ℂ) * (r : ℂ) * b) = ((4 * π * r : ℝ) : ℂ) * b := by push_cast; ring
  have hq : ‖q‖ ≤ 1 := by
    dsimp only [q]
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, hq4, Complex.re_ofReal_mul]
    have : 0 ≤ 4 * π * r * b.re := by have := hbre0; positivity
    linarith
  have hr2 : r ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hr_nn hr_le 2
  -- aa
  have ha : ‖aa‖ ≤ Ma * δ := by
    dsimp only [aa]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    dsimp [Ma, δ]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by gcongr) hc0.le
  -- bb
  have hbb_eq : bb = ((-(12 * π * r ^ 2 / c) : ℝ) : ℂ) * b := by
    dsimp only [bb]
    have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    push_cast; field_simp
  have hbb_norm : ‖bb‖ = 12 * π * r ^ 2 / c * ‖b‖ := by
    rw [hbb_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
  have hb : ‖q * bb‖ ≤ Mb * δ := by
    rw [norm_mul]
    have hbb : ‖bb‖ ≤ Mb * δ := by
      rw [hbb_norm]
      dsimp only [Mb, δ]
      rw [mul_one_div, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hc0.le
      calc 12 * π * r ^ 2 * ‖b‖ ≤ 12 * π * S ^ 2 * M := by gcongr
        _ = _ := by ring
    calc ‖q‖ * ‖bb‖ ≤ 1 * (Mb * δ) := by gcongr
      _ = _ := one_mul _
  -- cc
  have hcc_eq : cc = ((-κ / c : ℝ) : ℂ) * b⁻¹ := by
    dsimp only [cc]
    have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    push_cast; field_simp
  have hcc_norm : ‖cc‖ = |κ| / c * ‖b‖⁻¹ := by
    rw [hcc_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, abs_div, abs_neg,
      abs_of_pos hc0]
  have hc' : ‖cc‖ ≤ Mc * δ := by
    rw [hcc_norm]
    dsimp only [Mc, δ]
    have : ‖b‖⁻¹ ≤ m⁻¹ := inv_anti₀ hm hb_norm
    calc |κ| / c * ‖b‖⁻¹ ≤ |κ| / c * m⁻¹ := by gcongr
      _ = |κ| / m * (1 / c) := by field_simp
  -- eA
  let eA : ℂ := A - (1 + aa)
  have hu_sq : u ^ 2 ≤ 144 * S ^ 2 * δ ^ 2 := by
    dsimp only [u, δ]
    have : (12 * r / c) ^ 2 = 144 * r ^ 2 * (1 / c) ^ 2 := by field_simp; ring
    rw [this]
    have : 144 * r ^ 2 ≤ 144 * S ^ 2 := by linarith
    nlinarith [sq_nonneg (1 / c)]
  have heA : ‖eA‖ ≤ KA * δ ^ 2 := by
    have hαu : α * u = ℓ * r / c := by dsimp [α, u, ℓ]; field_simp; ring
    have hcast : eA = (((1 - u) ^ (-α) - (1 + α * u) : ℝ) : ℂ) := by
      dsimp only [eA, A, aa]
      rw [← hαu]; push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    refine (rpow_neg_alpha_two_term hα_pos hu0 hu1).trans ?_
    dsimp only [KA]
    calc α * (α + 1) * 2 ^ (α + 2) * u ^ 2 ≤ α * (α + 1) * 2 ^ (α + 2) * (144 * S ^ 2 * δ ^ 2) := by
          gcongr
      _ = _ := by ring
  -- eB
  let δc : ℂ := ((1 - rad - u / 2 : ℝ) : ℂ) * z₀
  let δ₂ : ℂ := ((u ^ 2 / 8 : ℝ) : ℂ) * z₀
  have hkey : ((u / 2 : ℝ) : ℂ) * z₀ = 4 * (π : ℂ) * (r : ℂ) * b := by
    rw [← hz₀_form]
    dsimp only [u]
    have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    push_cast; field_simp; ring
  have hB_eq : B = q * Complex.exp (-δc) := by
    dsimp only [B, q]
    rw [← Complex.exp_add]
    congr 1
    dsimp only [δc]
    push_cast at hkey ⊢
    linear_combination (-1 : ℂ) * hkey
  have hδ₂_eq : δ₂ = -bb := by
    dsimp only [δ₂, bb]
    rw [← hz₀_form]
    dsimp only [u]
    have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    push_cast; field_simp; ring
  have hz₀n : ‖z₀‖ = c * (2 * π / 3) * ‖b‖ := hz₀_norm
  have hδc_norm : ‖δc‖ ≤ 32 * π * S ^ 2 * M / c := by
    dsimp only [δc]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0, hz₀n]
    calc (1 - rad - u / 2) * (c * (2 * π / 3) * ‖b‖) ≤
          (2 * u ^ 2 / 9) * (c * (2 * π / 3) * ‖b‖) := by gcongr
      _ = 64 * π / 3 * r ^ 2 * ‖b‖ / c := by dsimp only [u]; field_simp; ring
      _ ≤ 32 * π * S ^ 2 * M / c := by
          refine div_le_div_of_nonneg_right ?_ hc0.le
          have : 64 * π / 3 * r ^ 2 * ‖b‖ ≤ 64 * π / 3 * S ^ 2 * M := by gcongr
          nlinarith [mul_nonneg (mul_nonneg hpi.le (sq_nonneg S)) hM]
  have hδc_le1 : ‖δc‖ ≤ 1 := by
    refine hδc_norm.trans ?_
    rw [div_le_one hc0]; exact hcδ
  have hdiff_norm : ‖δc - δ₂‖ ≤ 512 * π / 3 * S ^ 3 * M / c ^ 2 := by
    have : δc - δ₂ = (((1 - rad - u / 2) - u ^ 2 / 8 : ℝ) : ℂ) * z₀ := by
      dsimp only [δc, δ₂]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk2, hz₀n]
    calc ((1 - rad - u / 2) - u ^ 2 / 8) * (c * (2 * π / 3) * ‖b‖) ≤
          (4 * u ^ 3 / 27) * (c * (2 * π / 3) * ‖b‖) := by gcongr
      _ = 512 * π / 3 * r ^ 3 * ‖b‖ / c ^ 2 := by dsimp only [u]; field_simp; ring
      _ ≤ 512 * π / 3 * S ^ 3 * M / c ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have h3 : r ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ hr_nn hr_le 3
          have : 512 * π / 3 * r ^ 3 * ‖b‖ ≤ 512 * π / 3 * S ^ 3 * M := by gcongr
          exact this
  let eB : ℂ := B - q * (1 + bb)
  have heB : ‖eB‖ ≤ KB * δ ^ 2 := by
    have hexp := Complex.norm_exp_sub_one_sub_id_le (x := -δc) (by rw [norm_neg]; exact hδc_le1)
    rw [norm_neg] at hexp
    have hform : eB = q * ((Complex.exp (-δc) - 1 - (-δc)) - (δc - δ₂)) := by
      dsimp only [eB]
      rw [hB_eq]
      have : bb = -δ₂ := by rw [hδ₂_eq]; ring
      rw [this]; ring
    rw [hform, norm_mul]
    have h1 : ‖(Complex.exp (-δc) - 1 - (-δc)) - (δc - δ₂)‖ ≤ KB * δ ^ 2 := by
      calc _ ≤ ‖Complex.exp (-δc) - 1 - (-δc)‖ + ‖δc - δ₂‖ := norm_sub_le _ _
        _ ≤ ‖δc‖ ^ 2 + ‖δc - δ₂‖ := by gcongr
        _ ≤ (32 * π * S ^ 2 * M / c) ^ 2 + 512 * π / 3 * S ^ 3 * M / c ^ 2 := by
            gcongr
        _ = KB * δ ^ 2 := by dsimp only [KB, δ]; field_simp
    calc ‖q‖ * _ ≤ 1 * (KB * δ ^ 2) := by gcongr
      _ = _ := one_mul _
  -- eC
  let eC : ℂ := C - (1 + cc)
  have hκeq : ((4 * (p : ℂ) ^ 2 - 1) / (8 * z₀)) = (κ : ℂ) / ((c : ℂ) * b) := by
    rw [← hz₀_form]; dsimp only [κ]
    have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have hπc : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast; field_simp; ring
  have hcc_alt : cc = -((4 * (p : ℂ) ^ 2 - 1) / (8 * z₀)) := by
    rw [hκeq]; dsimp only [cc]
    have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    field_simp
  have hrad_c : (rad : ℂ) ≠ 0 := by exact_mod_cast hrad_pos.ne'
  have hW8 : (4 * (p : ℂ) ^ 2 - 1) / (8 * W) = (κ : ℂ) / ((c : ℂ) * b) * (rad : ℂ)⁻¹ := by
    rw [← hκeq]; dsimp only [W]; field_simp
  have hsplit : eC = (C - (1 - (4 * (p : ℂ) ^ 2 - 1) / (8 * W))) +
      (κ : ℂ) / ((c : ℂ) * b) * (1 - (rad : ℂ)⁻¹) := by
    dsimp only [eC]
    rw [hcc_alt, mul_sub, mul_one, ← hW8, ← hκeq]; ring
  have hrad_inv : ‖1 - (rad : ℂ)⁻¹‖ ≤ 2 * u := by
    have h1 : (1 : ℂ) - (rad : ℂ)⁻¹ = (((1 - rad⁻¹ : ℝ)) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
    have h1rad : 1 - rad = u / (1 + rad) := by
      have hne : 1 + rad ≠ 0 := by linarith only [hrad_pos]
      have hmul : (1 - rad) * (1 + rad) = u := by
        have : (1 - rad) * (1 + rad) = 1 - rad ^ 2 := by ring
        linarith only [this, hrad_sq]
      exact eq_div_of_mul_eq hne hmul
    have h1' : rad⁻¹ - 1 = (1 - rad) / rad := by field_simp [hrad_pos.ne']
    rw [abs_sub_comm, h1', abs_of_nonneg (div_nonneg (by linarith only [hrad_le1]) hrad_pos.le), h1rad, div_div]
    calc u / ((1 + rad) * rad) ≤ u / (1 * (1 / 2)) := by
          refine div_le_div_of_nonneg_left hu0 (by norm_num) ?_; nlinarith only [hrad_ge]
      _ = 2 * u := by ring
  have ht2 : ‖(κ : ℂ) / ((c : ℂ) * b) * (1 - (rad : ℂ)⁻¹)‖ ≤ 24 * |κ| * S / m * δ ^ 2 := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hc0.le]
    have hn : |κ| / (c * ‖b‖) ≤ |κ| / (c * m) := by
      gcongr
    calc |κ| / (c * ‖b‖) * ‖1 - (rad : ℂ)⁻¹‖ ≤ |κ| / (c * m) * (2 * u) := by gcongr
      _ = 24 * |κ| * r / m * δ ^ 2 := by dsimp only [u, δ]; field_simp; ring
      _ ≤ 24 * |κ| * S / m * δ ^ 2 := by gcongr
  have ht1 : ‖C - (1 - (4 * (p : ℂ) ^ 2 - 1) / (8 * W))‖ ≤ 3 * √(2 * π) * Cp / μ ^ 2 * δ ^ 2 := by
    have hW2 : 2 ≤ W.re := by
      have : 18 ≤ c * μ := hcμ
      linarith
    have hW18 : 18 ≤ ‖W‖ := hcμ.trans hWn_ge
    have hX := hCp hW2 hW18
    have hid : C - (1 - (4 * (p : ℂ) ^ 2 - 1) / (8 * W)) =
        (besselIC p W - besselTwoTermP p W) / besselOneTerm W := by
      dsimp only [C]; unfold besselTwoTermP; field_simp
    rw [hid, norm_div, norm_besselOneTerm hW_ne]
    have hE : (c * μ) ^ 2 / 2 ≤ Real.exp W.re := by
      have h1 := Real.pow_div_factorial_le_exp (c * μ) (by positivity) 2
      have h2 : Real.exp (c * μ) ≤ Real.exp W.re := Real.exp_le_exp.mpr hWre_ge
      norm_num [Nat.factorial] at h1
      linarith
    refine (div_le_div_of_nonneg_right hX (by positivity)).trans ?_
    refine (besselRatio_bound hCp_pos.le (by positivity) hWn_ge hE).trans ?_
    dsimp only [δ]; field_simp; exact le_refl _
  have heC : ‖eC‖ ≤ KC * δ ^ 2 := by
    rw [hsplit]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 3 * √(2 * π) * Cp / μ ^ 2 * δ ^ 2 + 24 * |κ| * S / m * δ ^ 2 := add_le_add ht1 ht2
      _ = KC * δ ^ 2 := by dsimp only [KC]; ring
  exact assembleC hδ0 hδ1 hMa hMb hMc hKA hKB hKC (by dsimp only [eA]; ring) (by dsimp only [eB]; ring)
    (by dsimp only [eC]; ring) hq ha hb hc' heA heB heC

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexShift.kernelKC_shift_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelKC_shift_expansion

end FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexShift
