import re
p='FctSplittingCont.lean'; t=open(p).read()
s=t.index('/-- A uniform corner bound `‖K₀A_ε(t)‖ ≤ C ‖t‖^{-1/2}`')
e=t.index('/-- The set `{0 ≤ Re ζ < 1, ζ ≠ 0}` on which `Ψ_c` is continuous. -/')
blk1=t[s:e]
s2=t.index('/-- **Continuity of the segment integral of `Ψ_c` up to the left edge**')
e2=t.index('/-- **Corner bound for `Ψ_c`**')
blk2=t[s2:e2]
def R(b,a,c=1):
    assert b.count(a)==c,(a[:70],b.count(a))
    return b.replace(a,c_str) if False else b.replace(a,c)
# bound_loc: header
h_old="""lemma fctWarpKA_bound_loc (hc : 0 < c) (hDc : ContinuousOn (fctDcompAt K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAt K4 c α ζ‖ ≤ B) {ρ R : ℝ} (hρ : ρ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, 0 ≤ t.re → t.re ≤ ρ → ‖t‖ ≤ R → t ≠ 0 →
      ‖fctWarpKA K4 ε c L1 α t‖ ≤ C * ‖t‖ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨r, M, hr, hM, hnear⟩ := fctWarpKA_near_zero (K4 := K4) (ε := ε) (L1 := L1) (α := α) hc hDb"""
h_new="""lemma fctWarpKAK_bound_loc (kind : StripKernelChoice) (hc : 0 < c)
    (hDc : ContinuousOn (fctDcompAtK kind K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAtK kind K4 c α ζ‖ ≤ B)
    (hHc : ContinuousOn (ctHGk kind ε) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1})
    (hHb : ∃ M : ℝ, ∀ᶠ ζ in 𝓝[closedStrip \\ {0}] (0 : ℂ), ‖ctHGk kind ε ζ‖ ≤ M * ‖ζ‖ ^ (-(5 / 2 : ℝ)))
    {ρ R : ℝ} (hρ : ρ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, 0 ≤ t.re → t.re ≤ ρ → ‖t‖ ≤ R → t ≠ 0 →
      ‖fctWarpKAK kind K4 ε c L1 α t‖ ≤ C * ‖t‖ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨r, M, hr, hM, hnear⟩ := fctWarpKAK_near_zero kind (K4 := K4) (ε := ε) (L1 := L1) (α := α) hc hDb hHb"""
assert blk1.count(h_old)==1, blk1.count(h_old)
blk1=blk1.replace(h_old,h_new)
blk1=blk1.replace("""  have hcont : ContinuousOn (fctWarpKA K4 ε c L1 α) K :=
    (fctWarpKA_continuousOn hc hDc).mono fun t ht =>""","""  have hcont : ContinuousOn (fctWarpKAK kind K4 ε c L1 α) K :=
    (fctWarpKAK_continuousOn kind hc hDc hHc).mono fun t ht =>""")
# remaining references in the bound_loc body: none expected
# psi integral continuity
blk1_head, blk1_tail = blk1, ''
blk1_tail=blk2
blk1_tail=blk1_tail.replace("""lemma fctPsi_integral_continuousOn (hc : 0 < c) (hDc : ContinuousOn (fctDcompAt K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAt K4 c α ζ‖ ≤ B) :
    ContinuousOn (fun ζ : ℂ => ∫ s in (0 : ℝ)..1, fctWarpKA K4 ε c L1 α ((s : ℂ) * ζ)) psiDom := by""",
"""lemma fctPsiK_integral_continuousOn (kind : StripKernelChoice) (hc : 0 < c)
    (hDc : ContinuousOn (fctDcompAtK kind K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAtK kind K4 c α ζ‖ ≤ B)
    (hHc : ContinuousOn (ctHGk kind ε) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1})
    (hHb : ∃ M : ℝ, ∀ᶠ ζ in 𝓝[closedStrip \\ {0}] (0 : ℂ), ‖ctHGk kind ε ζ‖ ≤ M * ‖ζ‖ ^ (-(5 / 2 : ℝ))) :
    ContinuousOn (fun ζ : ℂ => ∫ s in (0 : ℝ)..1, fctWarpKAK kind K4 ε c L1 α ((s : ℂ) * ζ)) psiDom := by""")
blk1_tail=blk1_tail.replace("""  obtain ⟨C, hC0, hC⟩ := fctWarpKA_bound_loc (K4 := K4) (ε := ε) (L1 := L1) (α := α) hc hDc hDb""",
"""  obtain ⟨C, hC0, hC⟩ := fctWarpKAK_bound_loc kind (K4 := K4) (ε := ε) (L1 := L1) (α := α) hc hDc hDb hHc hHb""")
blk1_tail=blk1_tail.replace("""  have hKA := fctWarpKA_continuousOn (K4 := K4) (ε := ε) (L1 := L1) (α := α) hc hDc""",
"""  have hKA := fctWarpKAK_continuousOn kind (K4 := K4) (ε := ε) (L1 := L1) (α := α) hc hDc hHc""")
blk1_tail=blk1_tail.replace("fctWarpKA K4 ε c L1 α","fctWarpKAK kind K4 ε c L1 α").replace("fctDcompAt K4 c α","fctDcompAtK kind K4 c α")
blk1_head=blk1_head.replace("fctWarpKA K4 ε c L1 α","fctWarpKAK kind K4 ε c L1 α").replace("fctDcompAt K4 c α","fctDcompAtK kind K4 c α")
blk2=blk1_tail
blk1=blk1_head
wr = '''/-- The star case of `fctWarpKAK_bound_loc` (a uniform corner bound on `{0 ≤ Re t ≤ ρ, ‖t‖ ≤ R, t ≠ 0}`). -/
lemma fctWarpKA_bound_loc (hc : 0 < c) (hDc : ContinuousOn (fctDcompAt K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAt K4 c α ζ‖ ≤ B) {ρ R : ℝ} (hρ : ρ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, 0 ≤ t.re → t.re ≤ ρ → ‖t‖ ≤ R → t ≠ 0 →
      ‖fctWarpKA K4 ε c L1 α t‖ ≤ C * ‖t‖ ^ (-(1 / 2 : ℝ)) :=
  fctWarpKAK_bound_loc .star hc hDc hDb (ctHG_continuousOn ε) (ctHG_bound ε) hρ

/-- The star case of `fctPsiK_integral_continuousOn`. -/
lemma fctPsi_integral_continuousOn (hc : 0 < c) (hDc : ContinuousOn (fctDcompAt K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAt K4 c α ζ‖ ≤ B) :
    ContinuousOn (fun ζ : ℂ => ∫ s in (0 : ℝ)..1, fctWarpKA K4 ε c L1 α ((s : ℂ) * ζ)) psiDom :=
  fctPsiK_integral_continuousOn .star hc hDc hDb (ctHG_continuousOn ε) (ctHG_bound ε)

'''
t=t[:s]+blk1+t[e:s2]+blk2+wr+t[e2:]
open(p,'w').write(t)
print('ok')
