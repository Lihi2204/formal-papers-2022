# The Norm of the Resolvent of the Volterra Operator

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of Thomas Ransford's paper *"The norm of the resolvent of the Volterra operator"* (`arXiv:2206.09937v2`).

## Formalization Notes

Source: Thomas Ransford, *"The norm of the resolvent of the Volterra operator"*, `arXiv:2206.09937v2` (25 July 2022), `manuscript.tex`.

### 1. Sign of $\tau/\pi$ for $\tau < 0$ in Section 3, Remark (3) (`manuscript.tex`, line 228)

- **Source location**: `manuscript.tex`, Section 3, Remark (3), lines 226–229 (`arXiv:2206.09937v2`):
  > Theorem 3.1 can be reformulated equivalently as saying that
  > $$\|(I - i\tau V)^{-1}\| = \frac{\tau}{\pi} + \sqrt{1 + \frac{\tau^2}{\pi^2}} \quad (\tau \in \mathbb{R}).$$
- **Mathematical note**: Writing $I - i\tau V = (-i\tau)\bigl(V - i(-\tau^{-1}) I\bigr)$ for $\tau \in \mathbb{R} \setminus \{0\}$ and applying Theorem 3.1 at $\beta = -\tau^{-1}$ introduces the norm factor $|-i\tau|^{-1} = |\tau|^{-1}$, giving
  $$\|(I - i\tau V)^{-1}\| = \frac{1}{|\tau|} \cdot \frac{1 + \sqrt{1 + \pi^2 / \tau^2}}{\pi / \tau^2} = \frac{|\tau|}{\pi} + \sqrt{1 + \frac{\tau^2}{\pi^2}}.$$
  This agrees with the displayed expression for $\tau \ge 0$, whereas for $\tau < 0$ the first term has $|\tau|/\pi = -\tau/\pi$ rather than $\tau/\pi$ (reflecting the even symmetry $\|(I - i\tau V)^{-1}\| = \|(I + i\tau V)^{-1}\|$ from Remark (1) and the lower bound $\|(I - \nu V)^{-1}\| > 1$ for $\nu \notin (-\infty, 0]$ from Remark (2)). For instance, at $\tau = -\pi$, Theorem 3.1 yields $\|(I + i\pi V)^{-1}\| = 1 + \sqrt{2}$, while $(-\pi)/\pi + \sqrt{1 + (-\pi)^2/\pi^2} = -1 + \sqrt{2}$.
- **Lean counterexample on the Volterra operator**:
  - `Papers.arxiv_2206_09937.norm_one_sub_imag_neg_pi_volterraL2CLM_inv_counterexample` in `Papers/arxiv_2206_09937/ResolventNorm.lean` proves on `MeasureTheory.volterraL2CLM ℂ` that at $\tau = -\pi$, $\|(I - i(-\pi) V)^{-1}\| = 1 + \sqrt{2}$ whereas $(-\pi)/\pi + \sqrt{1 + (-\pi)^2/\pi^2} = -1 + \sqrt{2}$, so the two quantities are unequal.
  - `Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv_ne_of_neg` proves the disequality for every $\tau < 0$.
- **Amended statement proved in Lean**:
  - `Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv` in `Papers/arxiv_2206_09937/ResolventNorm.lean` proves $\|(I - i\tau V)^{-1}\| = |\tau|/\pi + \sqrt{1 + \tau^2/\pi^2}$ for all $\tau \in \mathbb{R}$ (with `Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv_of_nonneg` specializing to $\tau/\pi + \sqrt{1 + \tau^2/\pi^2}$ for $\tau \ge 0$, and `Papers.arxiv_2206_09937.norm_one_add_imag_smul_volterraL2CLM` giving $\|I + i\tau V\| = |\tau|/\pi + \sqrt{1 + \tau^2/\pi^2}$ for all $\tau \in \mathbb{R}$).

## Source & Attribution

- **Title**: *The norm of the resolvent of the Volterra operator*
- **Author**: Thomas Ransford (Département de mathématiques et de statistique, Université Laval, Québec City)
- **Source**: `arXiv:2206.09937v2` (dated 25 July 2022; initial submission 20 June 2022), https://arxiv.org/abs/2206.09937
- **Copyright**: Copyright (c) 2022 Thomas Ransford, retained under the license below.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work is provided "as-is" without warranties of any kind, as set forth in the disclaimer of warranties and limitation of liability in Section 5 of `CC BY 4.0`.
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2206_09937/` and `Papers/arxiv_2206_09937.lean`, together with `README.md`, are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement by Thomas Ransford or any attribution party.

## Mathematical Scope

Every theorem, remark identity, operator property, and proof step in `arXiv:2206.09937v2` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conditional hypotheses.

Let $V \colon L^2([0, 1]; \mathbb{C}) \to L^2([0, 1]; \mathbb{C})$ be the classical Volterra integration operator

$$(Vf)(x) := \int_0^x f(t)\,dt,$$

modeled as the bounded linear operator `MeasureTheory.volterraL2CLM ℂ` on `MeasureTheory.Lp ℂ 2 MeasureTheory.unitIccMeasure`. The formalization establishes:

1. **Classical Volterra operator properties (Section 1)**: compactness of $V$, Hilbert-space adjoint $(V^* f)(x) = \int_x^1 f(t)\,dt$ almost everywhere, quasinilpotency and spectrum $\sigma(V) = \{0\}$, invertibility of $V - \mu I$ for every $\mu \in \mathbb{C} \setminus \{0\}$ and of $I - \nu V$ for every $\nu \in \mathbb{C}$, and Halmos's norm formula $\|V\| = 2/\pi$.
2. **Exact resolvent norm across $\mathbb{C} \setminus \{0\}$ (Section 2, Theorem 2.1 & Figure 1)**: for $\mu = \alpha + i\beta \in \mathbb{C} \setminus \{0\}$:
   - **(i)** If $\alpha > \beta^2$, then $\|(V - \mu I)^{-1}\| = 1 / \sqrt{\alpha^2 - \gamma^2}$, where $\gamma$ is the unique root in $(0, \alpha)$ of $\coth(\gamma / (\beta^2 + \gamma^2)) = \alpha / \gamma$.
   - **(ii)** If $\alpha = \beta^2$, then $\|(V - \mu I)^{-1}\| = 1 / \alpha$.
   - **(iii)** If $\alpha < \beta^2$ and $\beta \ne 0$, then $\|(V - \mu I)^{-1}\| = 1 / \sqrt{\alpha^2 + \gamma^2}$, where $\gamma > 0$ is the unique root satisfying $\gamma / (\beta^2 - \gamma^2) \in (0, \pi)$ and $\cot(\gamma / (\beta^2 - \gamma^2)) = \alpha / \gamma$.
   - **(iv)** If $\alpha < 0$ and $\beta = 0$, then $\|(V - \mu I)^{-1}\| = 1 / |\alpha|$.
   (Figure 2 in `manuscript.tex` is an illustrative Maple contour map of $\mu \mapsto \|(V - \mu I)^{-1}\|$ at levels $2, 4, 8, 16, 32, 64$ computed from Theorem 2.1; `graphics/rnorm.pdf` is not included in the arXiv TeX source archive.)
3. **Symmetries, imaginary-axis closed form, and real-axis explosion (Section 3, Remarks (1)–(4), Theorems 3.1 & 3.2)**:
   - **Remark (1)**: conjugation symmetry $\|(V - \mu I)^{-1}\| = \|(V - \overline{\mu} I)^{-1}\|$ and unitary equivalence via $(Uf)(x) = f(1 - x)$.
   - **Remark (2)**: $\|(I - \nu V)^{-1}\| = 1$ for $\nu \in (-\infty, 0]$ and $\|(I - \nu V)^{-1}\| > 1$ for $\nu \in \mathbb{C} \setminus (-\infty, 0]$.
   - **Theorem 3.1 & Remark (3)**: $\|(V - i\beta I)^{-1}\| = (1 + \sqrt{1 + \beta^2 \pi^2}) / (\pi \beta^2)$ for $\beta \ne 0$; Pedersen's unitary equivalence $(I - i\tau V)^{-1} = W_\tau (I + i\tau V) W_\tau^{-1}$ via $(W_\tau f)(x) = e^{i\tau x} f(x)$; and $\|(I - i\tau V)^{-1}\| = \|I + i\tau V\| = |\tau|/\pi + \sqrt{1 + \tau^2/\pi^2}$ for all $\tau \in \mathbb{R}$ (noting the absolute value $|\tau|$ required when $\tau < 0$; see `## Formalization Notes`).
   - **Theorem 3.2 & Remark (4)**: as $\alpha \to 0^+$, $\|(V - \alpha I)^{-1}\| = \frac{e^{1/\alpha}}{2\alpha} + O\left(\frac{e^{-1/\alpha}}{\alpha^2}\right)$.
4. **Spectral and boundary-value ODE proof (Section 4)**: reduction of $\|(V - \mu I)^{-1}\|$ to the smallest subthreshold eigenvalue $\lambda = |\mu|^2 - \delta \in (0, |\mu|^2)$ of $(V - \mu I)^* (V - \mu I)$, smooth bootstrap of the integral equation on $[0, 1]$, equivalence with $\delta f'' + 2i\beta f' - f = 0$ under the two boundary conditions $\delta f'(0) + 2i\beta f(0) = 0$ and $\delta f(1) - \overline{\mu} \int_0^1 f = 0$, and full discriminant case analysis.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Eq. (1)) | `PaperLib.Analysis.IntegralEquation.ClassicalVolterra` | `MeasureTheory.volterraL2CLM`, `MeasureTheory.coeFn_volterraL2CLM`, `MeasureTheory.coeFn_adjoint_volterraL2CLM`, `MeasureTheory.isCompactOperator_volterraL2CLM`, `MeasureTheory.isQuasinilpotent_volterraL2CLM`, `MeasureTheory.spectrum_volterraL2CLM`, `MeasureTheory.norm_volterraL2CLM` |
| Section 2 (Theorem 2.1, Figure 1) | `Papers.arxiv_2206_09937.ResolventNorm`, `Papers.arxiv_2206_09937.TranscendentalRoots` | `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_main`, `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_case_i`, `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_eq_of_im_sq_lt_re`, `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_of_re_eq_im_sq`, `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_case_iii`, `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_eq_of_re_lt_im_sq`, `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_of_re_neg_of_im_zero`, `Papers.arxiv_2206_09937.volterraResolvent_four_regions_nonvacuous` |
| Section 3, Remarks (1) & (3) unitary equivalences | `Papers.arxiv_2206_09937.CompactSpectralNorm` | `Papers.arxiv_2206_09937.volterraL2CLM_sub_inv_eq_unitIccRev_conj`, `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_conj`, `Papers.arxiv_2206_09937.unitIccExpModLIE`, `Papers.arxiv_2206_09937.one_sub_imag_smul_volterraL2CLM_inv_eq_conj`, `Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv_eq` |
| Section 3, Remark (2), Theorem 3.1, Theorem 3.2 | `Papers.arxiv_2206_09937.ResolventNorm`, `Papers.arxiv_2206_09937.TranscendentalRoots` | `Papers.arxiv_2206_09937.norm_one_sub_real_smul_volterraL2CLM_inv_of_nonpos`, `Papers.arxiv_2206_09937.one_lt_norm_one_sub_smul_volterraL2CLM_inv`, `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_imag_inv`, `Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv`, `Papers.arxiv_2206_09937.norm_one_add_imag_smul_volterraL2CLM`, `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_real_inv_explosion_isBigO` |
| Section 4 (spectral & ODE reduction) | `Papers.arxiv_2206_09937.CompactSpectralNorm`, `Papers.arxiv_2206_09937.BoundaryValueODE`, `Papers.arxiv_2206_09937.TranscendentalRoots` | `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_of_min_eigenvalue`, `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_of_no_eigenvalue_lt`, `Papers.arxiv_2206_09937.volterra_gram_eigenvalue_iff_ae_integral`, `Papers.arxiv_2206_09937.exists_volterra_gram_eigenvector_iff_ode`, `Papers.arxiv_2206_09937.exists_eigenvector_sub_iff_coth_of_im_sq_lt`, `Papers.arxiv_2206_09937.exists_eigenvector_sub_iff_eq_re_of_eq_im_sq`, `Papers.arxiv_2206_09937.exists_eigenvector_sub_iff_cot_of_lt_im_sq`, `Papers.arxiv_2206_09937.existsUnique_volterraHyperbolicRoot`, `Papers.arxiv_2206_09937.existsUnique_volterraTrigRoot` |
