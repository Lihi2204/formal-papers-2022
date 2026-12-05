module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Comerford, Anca Radulescu, Kieran
   Cavanagh, "Mandelbrot sets for fixed template iterations", arXiv:2206.03605,
   https://arxiv.org/abs/2206.03605v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03605.Defs
public import Papers.arxiv_2206_03605.Perturbation
public import Papers.arxiv_2206_03605.Connectedness
public import Papers.arxiv_2206_03605.Boundedness
public import Papers.arxiv_2206_03605.Semicontinuity

/-!
# Mandelbrot Sets for Fixed Template Iterations (`arXiv:2206.03605v1`)

Complete Lean 4 formalization of Mark Comerford, Anca Rădulescu, and Kieran Cavanagh,
*"Mandelbrot sets for fixed template iterations"* (`arXiv:2206.03605v1`, `math.DS`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
custom axioms.

## Module Architecture

- `Papers.arxiv_2206_03605.Defs`: unicritical step maps, finite template compositions
  $Q^{s,c,\mathrm{deg}}_{m,n}$, shift operator $\sigma$, iterated basins of infinity
  $\mathcal{A}^s_{\infty,m}$, filled Julia sets $\mathcal{K}^s_m$, Julia sets $\mathcal{J}^s_m$,
  complete invariance (**Lemma 1.1**), fixed-template Mandelbrot sets $\mathcal{M}^s$, full
  templates, template series metric $\lVert s - \tilde{s} \rVert$, and product metric on
  $\mathbb{C}^D \times \{2, \dots, d\}^D$.
- `Papers.arxiv_2206_03605.Perturbation`: quadratic fixed points $\alpha, \beta$ (attracting
  and repelling), uniform perturbation stability of the basin of infinity (**Lemma 3.3**),
  membership of $((\tfrac{1}{2}-\varepsilon_0, \tfrac{1}{4}-\varepsilon_1), (2,2))$ in
  $\mathcal{M}^{(0,1,1,\dots)}$, and the asymmetric $(0, 1, \dots, 1, 0)$ escape trap.
- `Papers.arxiv_2206_03605.Connectedness`: boundary connectedness criteria, connectedness
  dichotomy (**Lemma 1.2**), and identification of $\mathbb{C} \setminus \mathcal{J}^s_m$ with
  the extended normality locus of $\{Q^{s,c,\mathrm{deg}}_{m,n}\}_{n \ge m}$.
- `Papers.arxiv_2206_03605.Boundedness`: unboundedness of $\mathcal{M}^s$ for non-full
  templates, uniform bound $\mathcal{K}^s_m \subseteq \overline{D}(0,2)$ via Riemann mapping and
  Koebe quarter theorem (**Lemma 2.1**), and compactness of $\mathcal{M}^s$ for full templates
  (**Lemma 2.2**).
- `Papers.arxiv_2206_03605.Semicontinuity`: Hausdorff upper semicontinuity
  $\lim_{N \to \infty} d(\mathcal{M}^{s^N}, \mathcal{M}^s) = 0$ at full templates
  (**Theorem 3.1**), failure of lower semicontinuity and Hausdorff continuity at
  $s = (0, 1, 1, \dots)$ (**Theorem 3.2**), periodic approximation witness, and isometric
  $\mathbb{C}^2$-slice identification and semicontinuity results.
-/

public section

namespace Papers.arxiv_2206_03605

end Papers.arxiv_2206_03605
