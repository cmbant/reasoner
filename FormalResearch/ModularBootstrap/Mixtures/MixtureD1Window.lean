module

public import FormalResearch.ModularBootstrap.Mixtures.MixtureSpectralVague
public import FormalResearch.ModularBootstrap.Mixtures.SourceCardyWindow

/-!
# `pmix:rigidity`(a), `pmix:D1`: absolute window asymptotics of `2 π V_mix J_n`

`positive_mixtures.tex`, Theorem PM.12 (`pmix:rigidity`)(a), proof, the display of `ρ_mix(t) J_n(t)` on bounded
`u_n`-windows.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.Crossing

/-- The main exponent of `pmix:D1`: `(2/3) arsinh(1) n + (2π|a_1|/(3β)) n^{1/3}`. -/
noncomputable def d1Main (c : ℝ) : ℝ :=
  (2 / 3 : ℝ) * Real.arsinh 1 * c + (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * c ^ ((1 : ℝ) / 3)

/-- Real-parameter form of `src_airy_cardyV_mul_jAiry_asymp` at `t = T_*(c)`. -/
theorem src_airy_ref_tendsto (C : CommonSource) :
    Tendsto (fun c : ℝ =>
      (2 * Real.pi * C.src.cardyV (c / 12) (TStar c) * jAiry c (TStar c)) /
        ((2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) * C.src.ampl xiStar /
            (Real.sqrt 3 * betaTip)) * (c ^ (-(1 / 6 : ℝ)) * Real.exp (d1Main c))))
      atTop (𝓝 1) := by
  refine Filter.tendsto_iff_seq_tendsto.2 fun x hx => ?_
  have hu : Tendsto (fun n => uAiry (x n) (TStar (x n))) atTop (𝓝 (airyZero 1)) := by
    have := (tendsto_uAiry_shift 0).comp hx
    simpa [Function.comp_def] using this
  have h := src_airy_cardyV_mul_jAiry_asymp C hx hu
  dsimp only at h
  refine h.congr fun n => ?_
  simp only [d1Main, Function.comp, sub_self, mul_zero, add_zero]

/-- For `t ≤ 0` the chart is `u_c(t) = β ξ_* c^{2/3}`, so for large `c` a window `|u_c(t) - a_1| ≤ r` forces `t > 0`. -/
lemma eventually_window_pos (r : ℝ) :
    ∀ᶠ c : ℝ in atTop, ∀ t : ℝ, |uAiry c t - airyZero 1| ≤ r → 0 < t := by
  have h1 : Tendsto (fun c : ℝ => betaTip * xiStar * c ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
      (mul_pos betaTip_pos xiStar_pos)
  filter_upwards [h1.eventually_gt_atTop (|airyZero 1| + r), eventually_gt_atTop 0] with c hc hc0 t ht
  by_contra hneg
  have hneg := not_lt.1 hneg
  have hs : Real.sqrt (3 * t / c) = 0 := Real.sqrt_eq_zero_of_nonpos (by
    have : 3 * t / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc0.le
    exact this)
  have hu : uAiry c t = betaTip * xiStar * c ^ ((2 : ℝ) / 3) := by
    unfold uAiry; rw [hs]; ring
  rw [hu] at ht
  have := abs_le.1 ht
  have h2 : airyZero 1 ≤ |airyZero 1| := le_abs_self _
  linarith [this.2]

/-- Bracket in `t` for a window in `u`: `|u_c(t) - a_1| ≤ r` gives `|t - T_*(c)| ≤ 2 c_* r c^{1/3}`, for large `c`. -/
lemma eventually_window_bracket {r : ℝ} (hr : 0 < r) :
    ∀ᶠ c : ℝ in atTop, ∀ t : ℝ, |uAiry c t - airyZero 1| ≤ r →
      |t - TStar c| ≤ 2 * cStar * r * c ^ ((1 : ℝ) / 3) := by
  have hβ := betaTip_pos
  have hξ := xiStar_pos
  have hcs : 3 * betaTip * (2 * cStar * r) / (2 * xiStar) = 2 * r := by
    unfold cStar; field_simp
  have hcs' : 3 * betaTip * (-(2 * cStar * r)) / (2 * xiStar) = -(2 * r) := by
    unfold cStar; field_simp
  have h1 := tendsto_uAiry_shift (2 * cStar * r)
  have h2 := tendsto_uAiry_shift (-(2 * cStar * r))
  rw [hcs] at h1
  rw [hcs'] at h2
  have e1 : ∀ᶠ c : ℝ in atTop, uAiry c (TStar c + 2 * cStar * r * c ^ ((1 : ℝ) / 3)) < airyZero 1 - r :=
    h1.eventually (gt_mem_nhds (by linarith))
  have e2 : ∀ᶠ c : ℝ in atTop,
      airyZero 1 + r < uAiry c (TStar c + -(2 * cStar * r) * c ^ ((1 : ℝ) / 3)) :=
    h2.eventually (lt_mem_nhds (by linarith))
  filter_upwards [e1, e2, eventually_gt_atTop 0] with c h1c h2c hc0 t ht
  have hab := abs_le.1 ht
  have hlt : t < TStar c + 2 * cStar * r * c ^ ((1 : ℝ) / 3) := by
    by_contra hge
    have hge := not_lt.1 hge
    have := uAiry_antitone hc0 hge
    linarith [hab.1]
  have hgt : TStar c + -(2 * cStar * r) * c ^ ((1 : ℝ) / 3) < t := by
    by_contra hge
    have hge := not_lt.1 hge
    have := uAiry_antitone hc0 hge
    linarith [hab.2]
  rw [abs_le]
  constructor <;> nlinarith [hlt, hgt]

/-- `|log y| ≤ log 2` for `y ∈ [1/2, 2]`. -/
lemma abs_log_le_log_two {y : ℝ} (h1 : 1 / 2 ≤ y) (h2 : y ≤ 2) : |Real.log y| ≤ Real.log 2 := by
  have hy : 0 < y := by linarith
  rw [abs_le]
  constructor
  · have : Real.log (1 / 2) ≤ Real.log y := Real.log_le_log (by norm_num) h1
    rw [one_div, Real.log_inv] at this
    linarith
  · exact Real.log_le_log hy h2

/-- Cube roots of charges differing by `d` (with `c - d ≥ 1`) differ by at most `d`. -/
lemma cbrt_sub_bounds {c d : ℝ} (hd : 0 ≤ d) (hc : 1 ≤ c - d) :
    0 ≤ c ^ ((1 : ℝ) / 3) - (c - d) ^ ((1 : ℝ) / 3) ∧
      c ^ ((1 : ℝ) / 3) - (c - d) ^ ((1 : ℝ) / 3) ≤ d := by
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < c - d := by linarith
  set a := c ^ ((1 : ℝ) / 3) with ha
  set b := (c - d) ^ ((1 : ℝ) / 3) with hb
  have ha3 : a ^ 3 = c := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hb3 : b ^ 3 = c - d := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hc1.le]; norm_num
  have hb1 : 1 ≤ b := Real.one_le_rpow hc (by norm_num)
  have hab : b ≤ a := Real.rpow_le_rpow hc1.le (by linarith) (by norm_num)
  refine ⟨by linarith, ?_⟩
  have key : (a - b) * (a ^ 2 + a * b + b ^ 2) = d := by
    have : (a - b) * (a ^ 2 + a * b + b ^ 2) = a ^ 3 - b ^ 3 := by ring
    rw [this]; linarith
  have hS : 1 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hS (sub_nonneg.2 hab)]

lemma d1Main_sub_le {c d : ℝ} (hd : 0 ≤ d) (hc : 1 ≤ c - d) :
    |d1Main (c - d) - d1Main c| ≤
      d * ((2 / 3 : ℝ) * Real.arsinh 1 + 2 * Real.pi * |airyZero 1| / (3 * betaTip)) := by
  obtain ⟨h0, h1⟩ := cbrt_sub_bounds hd hc
  have hk : 0 ≤ 2 * Real.pi * |airyZero 1| / (3 * betaTip) := by
    have := betaTip_pos; positivity
  have hA : 0 ≤ Real.arsinh 1 := Real.arsinh_nonneg_iff.2 zero_le_one
  unfold d1Main
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hk, mul_nonneg hk h0, mul_nonneg hA hd]

lemma jAiry_pos_of {c s : ℝ} (hc : 0 < c) (hs : 0 < s) : 0 < jAiry c s := by
  have hβ := betaTip_pos
  unfold jAiry
  have h1 : 0 < √(3 * s / c) := Real.sqrt_pos.mpr (by positivity)
  have h2 := Real.rpow_pos_of_pos hc ((1 : ℝ) / 3)
  positivity

/-- **`pmix:rigidity`(a), window asymptotics of `2 π V_mix J_n` (log form), original chart.**  For a positive
finite mixture there is `K` (depending only on `M`) such that for every `r > 0` and all large `c`, every `t` with
`|u_c(t) - a_1| ≤ r` has `t > 0` and
`|log (2π V_mix(c/12, t) J_c(t)) - ((2/3) arsinh(1) c + (2π|a_1|/(3β)) c^{1/3} - (1/6) log c)|
  ≤ 2 (π/ξ_* + 1) c_* r c^{1/3} + K`.
Proof: rebase to the common source `C` at `c' = c - 12 r_min` (`rebase_cardyV`, `rebase_c_J`,
`rebase_window_rev`), the uniform window ratio `src_cardyV_mul_jAiry_window_ratio` against the reference point
`t₀ = T_*(c')`, and the reference asymptotic `src_airy_ref_tendsto`. -/
theorem mix_log_cardyV_mul_jAiry_window (M : MixtureData) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r →
      ∀ᶠ c : ℝ in atTop, ∀ t : ℝ, |uAiry c t - airyZero 1| ≤ r →
        0 < t ∧ 0 < 2 * Real.pi * M.toSource.cardyV (c / 12) t * jAiry c t ∧
          |Real.log (2 * Real.pi * M.toSource.cardyV (c / 12) t * jAiry c t) -
            (d1Main c - (1 / 6 : ℝ) * Real.log c)| ≤
          2 * (Real.pi / xiStar + 1) * cStar * r * c ^ ((1 : ℝ) / 3) + K := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀ with hC
  set ρm := M.rmin with hρm
  have hρ0 : 0 ≤ ρm := M.rmin_nonneg
  have hξ := xiStar_pos
  have hβ := betaTip_pos
  set amp : ℝ := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) * C.src.ampl xiStar /
    (Real.sqrt 3 * betaTip) with hamp
  have hamp0 : 0 < amp := by
    have := C.ampl_pos xiStar_pos
    have h3 : 0 < Real.sqrt 3 := by positivity
    rw [hamp]; positivity
  have hAopt : 0 ≤ Aopt := by unfold Aopt cStar; have := xiStar_pos; positivity
  have hxiBar : 0 < xiBar := by unfold xiBar; positivity
  set K₂ : ℝ := 12 * ρm * (xiBar + Aopt) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  set kk : ℝ := (2 / 3 : ℝ) * Real.arsinh 1 + 2 * Real.pi * |airyZero 1| / (3 * betaTip) with hkk
  have hkk0 : 0 ≤ kk := by
    have hA : 0 ≤ Real.arsinh 1 := Real.arsinh_nonneg_iff.2 zero_le_one
    rw [hkk]; positivity
  refine ⟨4 * Real.log 2 + |Real.log amp| + 12 * ρm * kk + (Real.pi / xiStar + 1) * K₂,
    by positivity, fun r hr => ?_⟩
  -- eventual facts
  have e0 : ∀ᶠ c : ℝ in atTop, max (24 * ρm) (12 * ρm + 1) ≤ c := eventually_ge_atTop _
  have e1 := eventually_window_pos r
  have e2 := eventually_window_bracket hr
  obtain ⟨n₃, hn₃1, hn₃⟩ := rebase_window_rev (|airyZero 1| + r) hρ0
  have e3 : ∀ᶠ c : ℝ in atTop, n₃ ≤ c := eventually_ge_atTop _
  have e4 : ∀ᶠ c : ℝ in atTop, |uAiry (c - 12 * ρm) (TStar (c - 12 * ρm)) - airyZero 1| < 1 := by
    have h := (tendsto_uAiry_shift 0).comp (tendsto_sub_const_atTop (12 * ρm))
    have h' : Tendsto (fun c : ℝ => uAiry (c - 12 * ρm) (TStar (c - 12 * ρm))) atTop (𝓝 (airyZero 1)) := by
      simpa [Function.comp_def] using h
    have := h'.eventually (Metric.ball_mem_nhds (airyZero 1) one_pos)
    filter_upwards [this] with c hc
    simpa [Real.dist_eq] using hc
  obtain ⟨c₀, hc₀, hW⟩ := src_cardyV_mul_jAiry_window_ratio C (M := |airyZero 1| + r + 1)
    (1 / 2) (by norm_num)
  have e5 : ∀ᶠ c : ℝ in atTop, c₀ ≤ c - 12 * ρm :=
    (tendsto_sub_const_atTop (12 * ρm)).eventually_ge_atTop c₀
  have e6 : ∀ᶠ c : ℝ in atTop, 1 / 2 ≤
      (2 * Real.pi * C.src.cardyV ((c - 12 * ρm) / 12) (TStar (c - 12 * ρm)) *
        jAiry (c - 12 * ρm) (TStar (c - 12 * ρm))) /
      (amp * ((c - 12 * ρm) ^ (-(1 / 6 : ℝ)) * Real.exp (d1Main (c - 12 * ρm)))) ∧
      (2 * Real.pi * C.src.cardyV ((c - 12 * ρm) / 12) (TStar (c - 12 * ρm)) *
        jAiry (c - 12 * ρm) (TStar (c - 12 * ρm))) /
      (amp * ((c - 12 * ρm) ^ (-(1 / 6 : ℝ)) * Real.exp (d1Main (c - 12 * ρm)))) ≤ 3 / 2 := by
    have h := (src_airy_ref_tendsto C).comp (tendsto_sub_const_atTop (12 * ρm))
    have h1 := h.eventually (Icc_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 3 / 2 by norm_num))
    filter_upwards [h1] with c hc
    exact hc
  filter_upwards [e0, e1, e2, e3, e4, e5, e6] with c hc0 hpos hbr hn3 hu4 hc5 href t ht
  have hc24 : 24 * ρm ≤ c := (le_max_left _ _).trans hc0
  have hc12 : 12 * ρm + 1 ≤ c := (le_max_right _ _).trans hc0
  have hcpos : 0 < c := by linarith
  have hc'1 : 1 ≤ c - 12 * ρm := by linarith
  have hc'0 : 0 < c - 12 * ρm := by linarith
  have htpos := hpos t ht
  have hu_c : |uAiry c t| ≤ |airyZero 1| + r := by
    have := abs_sub_abs_le_abs_sub (uAiry c t) (airyZero 1)
    have h2 := (abs_le.1 ht)
    linarith [abs_le.2 h2]
  have hu_c' : |uAiry (c - 12 * ρm) t| ≤ |airyZero 1| + r + 1 := hn₃ c hn3 t htpos hu_c
  have hT0 : 0 < TStar (c - 12 * ρm) := by unfold TStar; positivity
  have hu0 : |uAiry (c - 12 * ρm) (TStar (c - 12 * ρm))| ≤ |airyZero 1| + r + 1 := by
    have := abs_sub_abs_le_abs_sub (uAiry (c - 12 * ρm) (TStar (c - 12 * ρm))) (airyZero 1)
    linarith
  obtain ⟨-, -, h3, h4, h5⟩ := hW hc5 htpos hT0 hu_c' hu0
  set c' := c - 12 * ρm with hc'
  have hVm : ∀ s, M.toSource.cardyV (c / 12) s = C.src.cardyV (c' / 12) s := fun s => by
    have := M.rebase_cardyV (c / 12) s
    rw [← this]
    show M.rebase.toSource.cardyV (c / 12 - M.rmin) s = M.rebase.toSource.cardyV (c' / 12) s
    congr 1
    rw [hc']; ring
  have ha12 : 12 * C.a₀ ≤ c' := by
    have := (le_max_right _ _).trans hc₀
    linarith
  have hVpos : ∀ s, 0 < s → 0 < C.src.cardyV (c' / 12) s := fun s hs =>
    (C.at_ (a := c' / 12) (by linarith)).pos_V hs
  have hJ' := jAiry_pos_of hc'0 htpos
  have hJ'0 := jAiry_pos_of hc'0 hT0
  have hJc := jAiry_pos_of hcpos htpos
  have hVt := hVpos t htpos
  have hV0 := hVpos _ hT0
  -- Jacobian ratio
  have hρJ := rebase_c_J hρ0 (show (1 : ℝ) ≤ c by linarith) hc24 htpos
  set ρJ := jAiry c t / jAiry c' t with hρJdef
  have hρJpos : 0 < ρJ := div_pos hJc hJ'
  have hsmall : 12 * ρm / c ≤ 1 / 2 := by
    rw [div_le_iff₀ hcpos]; linarith
  have hρJb := abs_le.1 (hρJ.trans hsmall)
  have hlogρ : |Real.log ρJ| ≤ Real.log 2 := abs_log_le_log_two (by linarith) (by linarith)
  have hJeq : jAiry c t = ρJ * jAiry c' t := by
    rw [hρJdef]; field_simp
  -- names
  set a := C.src.cardyV (c' / 12) t * jAiry c' t with ha
  set b := C.src.cardyV (c' / 12) (TStar c') * jAiry c' (TStar c') with hb
  have ha0 : 0 < a := mul_pos hVt hJ'
  have hb0 : 0 < b := mul_pos hV0 hJ'0
  set g := c' * (2 * Real.pi / 3) * (√(3 * t / c') - √(3 * TStar c' / c')) with hg
  set q := Real.pi / min √(3 * t / c') √(3 * TStar c' / c') with hq
  -- the ratio estimate
  have hy3 : |Real.log (a / b * Real.exp (-g))| ≤ Real.log 2 := by
    have := abs_le.1 h3
    exact abs_log_le_log_two (by linarith) (by linarith)
  have hy3' : Real.log (a / b * Real.exp (-g)) = Real.log a - Real.log b - g := by
    rw [Real.log_mul (div_pos ha0 hb0).ne' (Real.exp_pos _).ne', Real.log_div ha0.ne' hb0.ne',
      Real.log_exp]; ring
  -- the reference estimate
  set Y0 := 2 * Real.pi * C.src.cardyV (c' / 12) (TStar c') * jAiry c' (TStar c') with hY0
  have hY0b : Y0 = 2 * Real.pi * b := by rw [hY0, hb]; ring
  have hY00 : 0 < Y0 := by rw [hY0b]; positivity
  have hden0 : 0 < amp * (c' ^ (-(1 / 6 : ℝ)) * Real.exp (d1Main c')) :=
    mul_pos hamp0 (mul_pos (Real.rpow_pos_of_pos hc'0 _) (Real.exp_pos _))
  have hr0 : |Real.log (Y0 / (amp * (c' ^ (-(1 / 6 : ℝ)) * Real.exp (d1Main c'))))| ≤ Real.log 2 := by
    have := href
    exact abs_log_le_log_two this.1 (by linarith [this.2])
  have hr0' : Real.log (Y0 / (amp * (c' ^ (-(1 / 6 : ℝ)) * Real.exp (d1Main c')))) =
      Real.log Y0 - (Real.log amp + (-(1 / 6 : ℝ)) * Real.log c' + d1Main c') := by
    rw [Real.log_div hY00.ne' hden0.ne', Real.log_mul hamp0.ne'
      (mul_pos (Real.rpow_pos_of_pos hc'0 _) (Real.exp_pos _)).ne',
      Real.log_mul (Real.rpow_pos_of_pos hc'0 _).ne' (Real.exp_pos _).ne', Real.log_rpow hc'0,
      Real.log_exp]; ring
  -- log of the target
  have hYt : 2 * Real.pi * M.toSource.cardyV (c / 12) t * jAiry c t = 2 * Real.pi * ρJ * a := by
    rw [hVm, hJeq, ha]; ring
  have hlogY : Real.log (2 * Real.pi * ρJ * a) =
      Real.log (2 * Real.pi) + Real.log ρJ + Real.log a := by
    rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul (by positivity) hρJpos.ne']
  have hlogY0 : Real.log Y0 = Real.log (2 * Real.pi) + Real.log b := by
    rw [hY0b, Real.log_mul (by positivity) hb0.ne']
  -- logs of the charges
  have hlc : 0 ≤ Real.log c - Real.log c' ∧ Real.log c - Real.log c' ≤ Real.log 2 := by
    constructor
    · have := Real.log_le_log hc'0 (show c' ≤ c by rw [hc']; linarith)
      linarith
    · have h2c : c ≤ 2 * c' := by rw [hc']; linarith
      have := Real.log_le_log hcpos h2c
      rw [Real.log_mul (by norm_num) hc'0.ne'] at this
      linarith
  have hd1 : |d1Main c' - d1Main c| ≤ 12 * ρm * kk :=
    d1Main_sub_le (c := c) (d := 12 * ρm) (by positivity) hc'1
  have hd1' := abs_le.1 hd1
  -- time offsets
  have hcb : 0 ≤ c ^ ((1 : ℝ) / 3) - c' ^ ((1 : ℝ) / 3) ∧
      c ^ ((1 : ℝ) / 3) - c' ^ ((1 : ℝ) / 3) ≤ 12 * ρm :=
    cbrt_sub_bounds (c := c) (d := 12 * ρm) (by positivity) hc'1
  obtain ⟨hcb0, hcb1⟩ := hcb
  have hTT : |TStar c - TStar c'| ≤ K₂ := by
    have e : TStar c - TStar c' = xiBar * (12 * ρm) +
        Aopt * (c ^ ((1 : ℝ) / 3) - c' ^ ((1 : ℝ) / 3)) := by
      unfold TStar; rw [hc']; ring
    rw [e, abs_of_nonneg (add_nonneg (by positivity) (mul_nonneg hAopt hcb0)), hK₂]
    have := mul_le_mul_of_nonneg_left hcb1 hAopt
    linarith only [this]
  have htt : |t - TStar c'| ≤ 2 * cStar * r * c ^ ((1 : ℝ) / 3) + K₂ := by
    calc |t - TStar c'| = |(t - TStar c) + (TStar c - TStar c')| := by ring_nf
      _ ≤ |t - TStar c| + |TStar c - TStar c'| := abs_add_le _ _
      _ ≤ _ := add_le_add (hbr t ht) hTT
  have hZ : 0 ≤ cStar * r * c ^ ((1 : ℝ) / 3) := by
    have := Real.rpow_pos_of_pos hcpos ((1 : ℝ) / 3)
    unfold cStar; positivity
  have hP : 0 ≤ Real.pi / xiStar := by positivity
  have hgb : |g| ≤ (Real.pi / xiStar + 1 / 2) * (2 * cStar * r * c ^ ((1 : ℝ) / 3) + K₂) := by
    have hq' : q ≤ Real.pi / xiStar + 1 / 2 := by
      have := (abs_le.1 h5).2; linarith
    calc |g| ≤ q * |t - TStar c'| := h4
      _ ≤ (Real.pi / xiStar + 1 / 2) * |t - TStar c'| :=
          mul_le_mul_of_nonneg_right hq' (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left htt (by positivity)
  have hgb2 : (Real.pi / xiStar + 1 / 2) * (2 * cStar * r * c ^ ((1 : ℝ) / 3) + K₂) ≤
      2 * (Real.pi / xiStar + 1) * cStar * r * c ^ ((1 : ℝ) / 3) + (Real.pi / xiStar + 1) * K₂ := by
    nlinarith only [hZ, hK₂0, hP]
  refine ⟨htpos, by rw [hYt]; positivity, ?_⟩
  rw [hYt, hlogY]
  have hg2 := abs_le.1 hgb
  have hρ2 := abs_le.1 hlogρ
  have hy2 := abs_le.1 hy3
  have hr2 := abs_le.1 hr0
  have hamp2 := neg_abs_le (Real.log amp)
  have hamp3 := le_abs_self (Real.log amp)
  rw [abs_le]
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hkd : 0 ≤ 12 * ρm * kk := by positivity
  constructor <;> linarith only [hd1'.1, hd1'.2, hlc.1, hlc.2, hg2.1, hg2.2, hρ2.1, hρ2.2, hy2.1, hy2.2,
    hr2.1, hr2.2, hy3', hr0', hlogY0, hgb2, hamp2, hamp3, hl2, hkd, hy3, hr0, hlogρ]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_airy_ref_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_airy_ref_tendsto

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_log_cardyV_mul_jAiry_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_log_cardyV_mul_jAiry_window

end FormalResearch.ModularBootstrap.Mixtures
