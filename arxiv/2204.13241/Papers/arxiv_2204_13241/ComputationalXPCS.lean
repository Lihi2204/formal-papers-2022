module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaswat Mohanty, Christopher B. Cooper, Hui
   Wang, Mengning Liang, Wei Cai, "Computational Approaches to Model X-ray Photon Correlation
   Spectroscopy from Molecular Dynamics", arXiv:2204.13241v2,
   https://arxiv.org/abs/2204.13241, DOI: https://doi.org/10.1088/1361-651X/ac860c. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13241.ContinuumCutoff
public import Papers.arxiv_2204_13241.DynamicalFFT
public import Papers.arxiv_2204_13241.ManyBodySiegert

/-!
# Computational XPCS & XSVS Synthesis

Umbrella synthesis module in `namespace Papers.arxiv_2204_13241` re-exporting the cross-section
XPCS/XSVS modules for Mohanty, Cooper, Wang, Liang, and Cai, *Computational Approaches to Model
X-ray Photon Correlation Spectroscopy from Molecular Dynamics*, `arXiv:2204.13241v2`
(`XPCS_paper.tex`):

- `Papers.arxiv_2204_13241.DynamicalFFT`: Gaussian-smeared time-averaged ISF (`eq:Fq_pq_alt`),
  Algorithm 2 discrete 3D torus FFT equivalence for dynamical ISF, $g_2$, finite-pulse intensity,
  and XSVS contrasts, time-dependent periodic wrapping invariance on `reciprocalLattice`, and the
  dynamical periodic-grid XPCS witness.
- `Papers.arxiv_2204_13241.ManyBodySiegert`: exact finite-$N$ 4-index many-body periodic
  Brownian intensity autocorrelation and Siegert relation ($\beta_0 = 1 - 1/N$, $N \to \infty$
  coherent limit $\beta_0 \to 1$), plus the continuous-path Wiener-space joint witness.
- `Papers.arxiv_2204_13241.ContinuumCutoff`: continuum truncated radial pair-correlation
  structure factor via 3D spherical-shell Fourier integration and sharp-cutoff negativity.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/
