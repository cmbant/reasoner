"""Generalise a star declaration to a kind-indexed block (text transform; wrappers written by hand).
usage (as a module): from ktrans import find_block, kblock
find_block(text, name) -> (start, end) char indices of the declaration incl. its preceding docstring.
kblock(block, name, kname) -> kind-indexed text with `set_option maxHeartbeats 400000 in`.
"""
import re
TOP = r'(/--|/-!|theorem |lemma |private lemma |noncomputable |def |abbrev |#|set_option |end |section|namespace|open |variable|instance|@\[)'
def find_block(text, name):
    m = re.search(r'^(?:private )?(?:theorem|lemma) ' + re.escape(name) + r'\b', text, re.M)
    if not m: raise ValueError('no decl ' + name)
    start = m.start()
    # include an immediately preceding docstring
    pre = text[:start]
    dm = re.search(r'/--(?:(?!-/)[\s\S])*-/\n$', pre)
    if dm and not re.search(r'\n\n$', pre[:dm.start()] + '\n') and pre[:dm.start()].endswith('\n'):
        start = dm.start()
    # end: next blank-line-separated top-level item
    e = re.compile(r'\n\n(?=' + TOP + ')').search(text, m.end())
    end = e.start() + 1 if e else len(text)
    return start, end
SUBS = [
 (r'\(ε = 1 \∨ ε = -1\)', 'kindEps kind ε'),
 (r'FctWarpSolveStmt K4', 'FctWarpSolveStmtK kind K4'),
 (r'\bfctPhiHat h\b', 'fctPhiHatK kind h'),
 (r'\bfctPhiHatAt K4\b', 'fctPhiHatAtK kind K4'),
 (r'\bfctPhiHatAt_left_eq_add_tail\b', 'fctPhiHatAt_left_eq_add_tailK kind'),
 (r'\bfctNcC K4\b', 'fctNcCK kind K4'),
 (r'\bfctNc h\b', 'fctNcK kind h'),
 (r'\bfctNcC_eq_fctNc hK4 h\b', 'fctNcK_facts kind hK4 h'),
 (r'\bfctBetaC K4\b', 'fctBetaCK kind K4'),
 (r'\bfctFint K4\b', 'fctFintK kind K4'),
 (r'\bfctCauchy K4\b', 'fctCauchyK kind K4'),
 (r'\bfctPhiC K4\b', 'fctPhiCK kind K4'),
 (r'\bfctPsi K4\b', 'fctPsiK kind K4'),
 (r'\bfctLeftTail K4\b', 'fctLeftTailK kind K4'),
 (r'\bfctDcompAt K4\b', 'fctDcompAtK kind K4'),
 (r'\bfctDcomp K4\b', 'fctDcompK kind K4'),
 (r'\bfctRightTail h\b', 'fctRightTailK kind h'),
 (r'\bfctWarpL1 h\b', 'fctWarpL1K kind h'),
 (r'\bfctWarpAlpha h\b', 'fctWarpAlphaK kind h'),
 (r'\bctHG ε\b', 'ctHGk kind ε'),
 (r'\bctHG_ne_zero_of_closed_band ε\b', 'ctHGk_ne_zero_of_closed_band kind ε'),
 (r'\bfctDcompAt_ne_zero\b', 'fctDcompAt_ne_zeroK kind'),
 (r'\bfctDescent_uncond hK4 h\b', 'fctDescent_uncondK kind hK4 h'),
 (r'\bfctDescent_uncond hK4\b', 'fctDescent_uncondK kind hK4'),
 (r'\bfctSplitting_setup hK4\b', 'fctSplitting_setupK kind hK4'),
 (r'\bfct_Nc_beta_bounds hK4\b', 'fct_Nc_beta_boundsK kind hK4'),
 (r'\bfctCauchy_line_deriv_bounds\b', 'fctCauchy_line_deriv_boundsK kind'),
 (r'\bfctCauchy_differentiableOn\b', 'fctCauchy_differentiableOnK kind'),
 (r'\bfctPhiHat_one_eq_one\b', 'fctPhiHat_one_eq_oneK kind'),
 (r'\bfctRightTail_bounds\b', 'fctRightTail_boundsK kind'),
 (r'\bfctPhiHat_right_bound\b', 'fctPhiHat_right_boundK kind'),
 (r'\bfctLeftTail_deriv_bounds\b', 'fctLeftTail_deriv_boundsK kind'),
 (r'\bfctPhiHat_left_c2\b', 'fctPhiHat_left_c2K kind'),
 (r'\bfctPsi_imag_small_bound\b', 'fctPsi_imag_small_boundK kind'),
 (r'\bfctPsi_imag_large_bound\b', 'fctPsi_imag_large_boundK kind'),
 (r'\bfctPhiHat_left_tail_EJ\b', 'fctPhiHat_left_tail_EJK kind'),
 (r'\bctWwarp PhiHat\b', 'ctWwarpK kind PhiHat'),
 (r'\bctWwarp \(fctPhiHatK kind h\)', 'ctWwarpK kind (fctPhiHatK kind h)'),
 (r'\bwarpMainDensity h\b', 'warpMainDensityK kind h'),
 (r'\bwarpLeftTailDensity h\b', 'warpLeftTailDensityK kind h'),
 (r'\bwarpRightTailDensity h\b', 'warpRightTailDensityK kind h'),
 (r'\bwarpMainNoRightDensity h\b', 'warpMainNoRightDensityK kind h'),
 (r'\bwarp_integrands_integrable hK4 h\b', 'warp_integrands_integrableK kind hK4 h'),
 (r'\bwarp_integrands_integrable\b', 'warp_integrands_integrableK kind'),
 (r'\bnormDensity_ctWwarp_split\b', 'normDensity_ctWwarp_splitK kind'),
 (r'\bfctWarpWinDummy\b', 'x'),
]
def kblock(block, name, kname=None):
    kname = kname or name + 'K'
    b = block
    b = re.sub(r'^((?:private )?)(theorem|lemma) ' + re.escape(name) + r'\b',
               lambda m: f'set_option maxHeartbeats 400000 in\nlemma {kname} (kind : StripKernelChoice) [KernelBandFacts kind]', b, count=1, flags=re.M)
    for a, c in SUBS:
        b = re.sub(a, c, b)
    return b
