p='FctSplittingSegment.lean'; t=open(p).read()
def block(start_marker, end_marker):
    s=t.index(start_marker); e=t.index(end_marker, s)
    return s,e
old_def='''noncomputable def fctWarpKA (K4 ε c L1 α : ℝ) (t : ℂ) : ℂ :=
  mellinK0 c t (fctXi1 L1) * fctWarpA K4 ε c L1 α t
'''
assert t.count(old_def)==1
new_def=old_def+'''
/-- `f(t) = K₀(t, ξ₁) A^{(kind)}_ε(t)`, the kind-generic integrand (`fctWarpKA` is the case `kind = .star`). -/
noncomputable def fctWarpKAK (kind : StripKernelChoice) (K4 ε c L1 α : ℝ) (t : ℂ) : ℂ :=
  mellinK0 c t (fctXi1 L1) * fctWarpAK kind K4 ε c L1 α t
'''
t=t.replace(old_def,new_def)
s,e=block('/-- `f` is continuous on `{0 ≤ Re t < 1, t ≠ 0}`. -/','/-- **The corner bound')
k=t[s:e]
s2,e2=block('/-- **The corner bound','/-- A function continuous on `(0, 1]`')
k2=t[s2:e2]
def R(a,b):
    global k
    assert k.count(a)==1,(a[:60],k.count(a))
    k=k.replace(a,b)
R("""lemma fctWarpKA_continuousOn {K4 ε c L1 α : ℝ} (hc : 0 < c) (hD : ContinuousOn (fctDcompAt K4 c α) closedStrip) :
    ContinuousOn (fctWarpKA K4 ε c L1 α) {t : ℂ | 0 ≤ t.re ∧ t.re < 1 ∧ t ≠ 0} := by""",
"""lemma fctWarpKAK_continuousOn (kind : StripKernelChoice) {K4 ε c L1 α : ℝ} (hc : 0 < c)
    (hD : ContinuousOn (fctDcompAtK kind K4 c α) closedStrip)
    (hH : ContinuousOn (ctHGk kind ε) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1}) :
    ContinuousOn (fctWarpKAK kind K4 ε c L1 α) {t : ℂ | 0 ≤ t.re ∧ t.re < 1 ∧ t ≠ 0} := by""")
R("""  have hH : ContinuousOn (ctHG ε) S := (ctHG_continuousOn ε).mono fun t ht =>""",
"""  have hHs : ContinuousOn (ctHGk kind ε) S := hH.mono fun t ht =>""")
R("""  unfold fctWarpKA fctWarpA
  exact hK0.mul (((hG.add (continuousOn_const.mul hP)).mul (hD.mono hSc)).mul hH)""",
"""  unfold fctWarpKAK fctWarpAK
  exact hK0.mul (((hG.add (continuousOn_const.mul hP)).mul (hD.mono hSc)).mul hHs)""")
k_bak=k; k=k2
R("""lemma fctWarpKA_near_zero {K4 ε c L1 α : ℝ} (hc : 0 < c) (hD : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAt K4 c α ζ‖ ≤ B) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ t : ℂ, 0 ≤ t.re → t.re < 1 → t ≠ 0 → ‖t‖ ≤ r →
      ‖fctWarpKA K4 ε c L1 α t‖ ≤ M * ‖t‖ ^ (-(1 / 2 : ℝ)) := by""",
"""lemma fctWarpKAK_near_zero (kind : StripKernelChoice) {K4 ε c L1 α : ℝ} (hc : 0 < c)
    (hD : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAtK kind K4 c α ζ‖ ≤ B)
    (hHb : ∃ M : ℝ, ∀ᶠ ζ in 𝓝[closedStrip \\ {0}] (0 : ℂ), ‖ctHGk kind ε ζ‖ ≤ M * ‖ζ‖ ^ (-(5 / 2 : ℝ))) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ t : ℂ, 0 ≤ t.re → t.re < 1 → t ≠ 0 → ‖t‖ ≤ r →
      ‖fctWarpKAK kind K4 ε c L1 α t‖ ≤ M * ‖t‖ ^ (-(1 / 2 : ℝ)) := by""")
R("""  obtain ⟨MH, hMH⟩ := ctHG_bound ε""","""  obtain ⟨MH, hMH⟩ := hHb""")
k2=k.replace('ctHG ε','ctHGk kind ε').replace('fctDcompAt K4 c α','fctDcompAtK kind K4 c α')
k2=k2.replace('unfold fctWarpKA fctWarpA','unfold fctWarpKAK fctWarpAK').replace('fctWarpKA K4 ε c L1 α','fctWarpKAK kind K4 ε c L1 α')
k=k_bak
k=k.replace('ctHG ε','ctHGk kind ε').replace('fctDcompAt K4 c α','fctDcompAtK kind K4 c α')
k=k.replace('unfold fctWarpKA fctWarpA','unfold fctWarpKAK fctWarpAK').replace('fctWarpKA K4 ε c L1 α','fctWarpKAK kind K4 ε c L1 α')
t=t[:s]+k+t[e:]
s2,e2=block('/-- **The corner bound','/-- A function continuous on `(0, 1]`')
t=t[:s2]+k2+t[e2:]
s,e=block('/-- **The segment integrand of `Ψ_c` is integrable**','/-- **Measurability of `F` along a vertical line')
k=t[s:e]
R("""lemma fctWarpKA_segment_integrable {K4 ε c L1 α : ℝ} (hc : 0 < c) (hDc : ContinuousOn (fctDcompAt K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAt K4 c α ζ‖ ≤ B) {ζ : ℂ} (h0 : 0 ≤ ζ.re) (h1 : ζ.re < 1) :
    IntervalIntegrable (fun s : ℝ => fctWarpKA K4 ε c L1 α ((s : ℂ) * ζ)) volume 0 1 := by""",
"""lemma fctWarpKAK_segment_integrable (kind : StripKernelChoice) {K4 ε c L1 α : ℝ} (hc : 0 < c)
    (hDc : ContinuousOn (fctDcompAtK kind K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAtK kind K4 c α ζ‖ ≤ B)
    (hH : ContinuousOn (ctHGk kind ε) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1})
    (hHb : ∃ M : ℝ, ∀ᶠ ζ in 𝓝[closedStrip \\ {0}] (0 : ℂ), ‖ctHGk kind ε ζ‖ ≤ M * ‖ζ‖ ^ (-(5 / 2 : ℝ)))
    {ζ : ℂ} (h0 : 0 ≤ ζ.re) (h1 : ζ.re < 1) :
    IntervalIntegrable (fun s : ℝ => fctWarpKAK kind K4 ε c L1 α ((s : ℂ) * ζ)) volume 0 1 := by""")
R("""  obtain ⟨r, M, hr, hM, hbd⟩ := fctWarpKA_near_zero (K4 := K4) (ε := ε) (L1 := L1) hc hDb""",
"""  obtain ⟨r, M, hr, hM, hbd⟩ := fctWarpKAK_near_zero kind (K4 := K4) (ε := ε) (L1 := L1) hc hDb hHb""")
R("""  · refine (fctWarpKA_continuousOn (ε := ε) (L1 := L1) hc hDc).comp (by fun_prop) fun s hs => ?_""",
"""  · refine (fctWarpKAK_continuousOn kind (ε := ε) (L1 := L1) hc hDc hH).comp (by fun_prop) fun s hs => ?_""")
t=t[:s]+k+t[e:]
open(p,'w').write(t)
print('ok')
