# Formalization of `arXiv:2201.07015v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the eigenvalues of the Laplacian on ellipsoids obtained as perturbation of unit sphere*
- **Author(s)**: Anandateertha Mangasuli and Aditya Tiwari
- **Source**: https://arxiv.org/abs/2201.07015v3 (submitted 2022-01-18; v3 updated 2023-04-26)
- **Source Paper License**: CC0-1.0 (https://creativecommons.org/publicdomain/zero/1.0/)
- **Copyright**: Dedicated to the public domain under CC0-1.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

* **Publication**: Published in *Annals of Global Analysis and Geometry* **63** (2023), Issue 3, DOI [`10.1007/s10455-023-09901-4`](https://doi.org/10.1007/s10455-023-09901-4) (`arXiv:2201.07015v3`).
* **Modules**: [`Papers/arxiv_2201_07015/`](Papers/arxiv_2201_07015/) (main theorem in [`Papers/arxiv_2201_07015/Main.lean`](Papers/arxiv_2201_07015/Main.lean)).

## Scope

The entire formalization is verified under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. Following Section 3 of the paper, the perturbative eigenvalue comparison theorems build on the two analytic perturbation theorems of S. Eswarathasan and T. Kolokolnikov (*Laplace–Beltrami spectrum of ellipsoids that are close to spheres and analytic perturbation theory*, *IMA Journal of Applied Mathematics*, 2021, DOI [`10.1093/imamat/hxab045`](https://doi.org/10.1093/imamat/hxab045), Theorems 2 and 4), proved in `PaperLib.Geometry.Riemannian.EllipsoidPerturbation`:

1. `TauCeti.Manifold.ek_biaxial_ellipsoid_perturbation` (Theorem 2 of Eswarathasan–Kolokolnikov 2021: asymptotic expansion and multiplicity structure for $E_{1+\alpha\epsilon,\,1+\alpha\epsilon,\,1+\beta\epsilon}$).
2. `TauCeti.Manifold.ek_triaxial_ellipsoid_perturbation` (Theorem 4 of Eswarathasan–Kolokolnikov 2021: asymptotic expansion of degree-$l$ clusters of $E_{1+\alpha\epsilon,\,1+\beta\epsilon,\,1+\gamma\epsilon}$ in terms of the eigenvalues of $M_{\cos,e}, M_{\sin,e}, M_{\cos,o}, M_{\sin,o}$).

Specifically:

* **Direct curvature, Lichnerowicz, tridiagonal, and counterexample results**:
  * Section 1 Lichnerowicz first-eigenvalue bound (`lichnerowicz_firstLaplaceEigenvalue`, `ellipsoid_laplaceEigenvalue_one_ge_of_curvature_ge`, `ellipsoid_laplaceEigenvalue_one_ge_sphere_of_curvature_ge_one`).
  * Section 2 Gaussian curvature extrema and equivalence criteria (`minGaussianCurvature_ellipsoid`, `maxGaussianCurvature_ellipsoid`, `curvature_biaxial_type_abb_iff`, `curvature_biaxial_type_aab_iff`, `curvature_triaxial_iff`, `curvature_perturbed_abc_implies`, `curvature_perturbed_abb_iff_sharp`, `curvature_perturbed_aab_iff`, `minGaussianCurvature_perturbed_triaxial_eq`, `curvature_perturbed_triaxial_iff`).
  * Algebraic positivity of first-order biaxial shifts (`biaxialShift_symm_eq`, `eaab_firstOrder_nonneg`, `eabb_firstOrder_nonneg`).
  * Anđelić–da Fonseca positive-definiteness criterion (`andelic_daFonseca_posDef`), diagonal positivity (`triaxial_diag_pos`), and block positive definiteness (`mcose_posDef`, `msine_posDef`, `cosino_posDef`, plus the block-positivity component of `triM_posDef`).
  * All compiling counterexamples in `## Formalization Notes` (`counterexample_bi1`, `counterexample_triaxial_kmin_formula`, `counterexample_perturb_cutoff`, `counterexample_perturb_cutoff_strict`, `counterexample_perturb_multiplicity_eq`, `counterexample_trispec_cutoff`).
* **Perturbative spectral comparison results (via `PaperLib.Geometry.Riemannian.EllipsoidPerturbation`)**:
  * `perturb_biaxial_spectrum`, `eaab_laplaceEigenvalue_ge_sphere`, `eabb_laplaceEigenvalue_ge_sphere` (uses `ek_biaxial_ellipsoid_perturbation`).
  * `trispec_perturbed_spectrum`, `triM_posDef` (uses `ek_triaxial_ellipsoid_perturbation`).
  * `main_theorem_ellipsoid_perturbation`, `main_theorem_ellipsoid_perturbation_exists`, and the five joint-satisfiability witnesses `main_witness_*` (uses both `ek_biaxial_ellipsoid_perturbation` and `ek_triaxial_ellipsoid_perturbation`, together with coordinate permutation invariance and homothetic sphere rescaling).

## Section-to-Module Mapping

| Paper Section (`main.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Theorem 1.1): Lichnerowicz bound | [`Curvature.lean`](Papers/arxiv_2201_07015/Curvature.lean) | `lichnerowicz_firstLaplaceEigenvalue`, `ellipsoid_laplaceEigenvalue_one_ge_sphere_of_curvature_ge_one` |
| Section 2.1 (Eq. (1)): Curvature extrema `K_{min}`, `K_{max}` | [`Curvature.lean`](Papers/arxiv_2201_07015/Curvature.lean) | `minGaussianCurvature_ellipsoid`, `maxGaussianCurvature_ellipsoid`, `one_le_gaussianCurvature_ellipsoid_iff` |
| Section 2.2 (Eqs. (2)–(4)): Axis conditions | [`Curvature.lean`](Papers/arxiv_2201_07015/Curvature.lean) | `curvature_biaxial_type_abb_iff`, `curvature_biaxial_type_aab_iff`, `curvature_triaxial_iff` |
| Section 2.3 (Eqs. (5)–(8)): Perturbation curvature conditions | [`Curvature.lean`](Papers/arxiv_2201_07015/Curvature.lean) | `curvature_perturbed_abc_implies`, `curvature_perturbed_abb_iff_sharp`, `curvature_perturbed_aab_iff`, `minGaussianCurvature_perturbed_triaxial_eq`, `curvature_perturbed_triaxial_iff` |
| Section 3.1 (Theorem 3.1, Remark 1, Eq. (9), Lemmas 3.1.1–3.1.2): Biaxial eigenvalues & shifts | [`Biaxial.lean`](Papers/arxiv_2201_07015/Biaxial.lean) | `perturb_biaxial_spectrum`, `biaxialShift_symm_eq`, `eaab_firstOrder_nonneg`, `eaab_laplaceEigenvalue_ge_sphere`, `eabb_firstOrder_nonneg`, `eabb_laplaceEigenvalue_ge_sphere` |
| Section 3.2 (Theorems 3.2–3.4, Eqs. (10)–(15), Lemmas 3.3.1–3.3.4): Triaxial blocks & spectrum | [`Triaxial.lean`](Papers/arxiv_2201_07015/Triaxial.lean) | `trispec_perturbed_spectrum`, `andelic_daFonseca_posDef`, `triaxial_diag_pos`, `mcose_posDef`, `msine_posDef`, `cosino_posDef`, `triM_posDef` |
| Section 3.2 (Theorem 3.5): Main eigenvalue comparison theorem & witnesses | [`Main.lean`](Papers/arxiv_2201_07015/Main.lean) | `main_theorem_ellipsoid_perturbation`, `main_theorem_ellipsoid_perturbation_exists`, `main_witness_triaxial_unordered`, `main_witness_biaxial_abb_zero`, `main_witness_biaxial_aab`, `main_witness_sphere_shrunk`, `main_witness_sphere_const` |

## Modeling Highlights

* **Genuine Riemannian Geometry**: Ellipsoids `Ellipsoid hA hB hC` are realized as smooth compact closed $2$-dimensional Riemannian submanifolds embedded in $\mathbb{R}^3$ via diagonal scaling of `UnitSphereTwo`, equipped with their induced Euclidean metric, Levi-Civita Ricci curvature, pointwise `gaussianCurvature`, and variational `laplaceEigenvalue`.
* **Exact Ordering-Free Main Theorem**: Unlike intermediate sections that fix $A \geq B \geq C$, `main_theorem_ellipsoid_perturbation` makes no ordering assumption on $(\alpha, \beta, \gamma)$ and reduces arbitrary triples via coordinate-permutation isometries (`ellipsoidPermIsometry`) to the triaxial, both biaxial (`E_{A,A,B}` and `E_{A,B,B}`, including $\alpha = 0 > \beta$), shrunken sphere (`α = β = γ < 0`), and constant sphere (`α = β = γ = 0`) regimes.
* **Formalization notes & Discrepancies**: Four statement discrepancies in `main.tex` (and minor typographic notes) are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Formalization Notes

Source audited: `main.tex` (Anandateertha Mangasuli and Aditya Tiwari, *On the eigenvalues of the Laplacian on ellipsoids obtained as perturbation of unit sphere*, `arXiv:2201.07015v3`, updated `2023-04-26`; published in *Annals of Global Analysis and Geometry* **63** (2023), Issue 3, DOI `10.1007/s10455-023-09901-4`). Line citations below refer directly to `main.tex`.

Each formal statement discrepancy below is accompanied by a compiling Lean counterexample on canonical ellipsoid manifolds satisfying all standing and local assumptions of the paper, together with the amended Lean theorem.

---

### 1. Spurious lower bound `α / β < ε` in Eq. (6) (`main.tex:108–113`)

* **Compiled source statement (`main.tex:108–113`)**: For a perturbed biaxial ellipsoid $E_{A,B,B}(\epsilon)$ with $A = 1 + \alpha\epsilon$ and $B = 1 + \beta\epsilon$ ($\epsilon > 0$), Eq. (6) asserts:
  $$K_{\min}(\epsilon) \geq 1 \;\text{and}\; A > B > 0 \iff \begin{cases} \alpha = 0 > \beta \;\text{and}\; 0 < \epsilon < -1/\beta, \\ 0 > \alpha > \beta \;\text{and}\; \alpha/\beta < \epsilon < -1/\beta. \end{cases}$$
* **Note**: In the second branch ($0 > \alpha > \beta$), the conditions $1 + \alpha\epsilon > 1 + \beta\epsilon > 0$ already hold iff $0 < \epsilon < -1/\beta$, while $K_{\min}(\epsilon) = (1 + \alpha\epsilon)^{-2} \geq 1$ holds iff $1 + \alpha\epsilon \leq 1$, which is automatic for all $\alpha < 0$ and $\epsilon > 0$ satisfying $1 + \alpha\epsilon > 0$. No lower bound $\alpha/\beta < \epsilon$ is needed; moreover, whenever $\alpha \leq -1$ (so $\alpha/\beta \geq -1/\beta$), the interval $(\alpha/\beta, -1/\beta)$ is empty even though small $\epsilon > 0$ satisfy both $A > B > 0$ and $K_{\min}(\epsilon) \geq 1$.
* **Lean counterexample**: `Papers.arxiv_2201_07015.counterexample_bi1` ([`Curvature.lean`](Papers/arxiv_2201_07015/Curvature.lean)) instantiates $(\alpha, \beta, \epsilon) = (-1, -2, 1/10)$ (`A = 9/10 > B = 4/5 > 0`, $K_{\min} = 100/81 \geq 1$), showing $\neg(\alpha/\beta < \epsilon)$.
* **Amended Lean theorem**: `Papers.arxiv_2201_07015.curvature_perturbed_abb_iff_sharp` ([`Curvature.lean`](Papers/arxiv_2201_07015/Curvature.lean)) proves the sharp equivalence for `0 < ε`: `0 ≥ α ∧ α > β ∧ ε < -1 / β`.

---

### 2. Denominator typo in `K_{min}(ε)` for triaxial ellipsoids (`main.tex:125`)

* **Compiled source statement (`main.tex:125`)**: Section 2.3.3 prints
  $$K_{\min}(\epsilon) = \frac{(1 + \gamma\epsilon)^2}{(1 + \beta\epsilon)^2 (1 + \gamma\epsilon)^2}.$$
* **Note**: By the unnumbered $K_{\min}$ display in Section 2.1 (`main.tex:69–72`, line `71`) and Section 2.2.3 (`main.tex:88`), $K_{\min}(E_{A,B,C}) = C^2 / (A^2 B^2)$ for $A \geq B \geq C > 0$. Substituting $A = 1 + \alpha\epsilon$, $B = 1 + \beta\epsilon$, $C = 1 + \gamma\epsilon$ gives denominator $(1 + \alpha\epsilon)^2 (1 + \beta\epsilon)^2$, whereas the printed $(1 + \gamma\epsilon)^2$ in the denominator cancels the numerator to $(1 + \beta\epsilon)^{-2}$ and disagrees with Eq. (8) immediately below (`main.tex:126–128`).
* **Lean counterexample**: `Papers.arxiv_2201_07015.counterexample_triaxial_kmin_formula` ([`Curvature.lean`](Papers/arxiv_2201_07015/Curvature.lean)) verifies at $(\alpha, \beta, \gamma, \epsilon) = (-1, -2, -3, 1/10)$ that `minGaussianCurvature` equals $4900 / 5184 \neq 100 / 64$.
* **Amended Lean theorem**: `Papers.arxiv_2201_07015.minGaussianCurvature_perturbed_triaxial_eq` ([`Curvature.lean`](Papers/arxiv_2201_07015/Curvature.lean)) proves $K_{\min}(\epsilon) = (1 + \gamma\epsilon)^2 / ((1 + \alpha\epsilon)^2 (1 + \beta\epsilon)^2)$, leading to `Papers.arxiv_2201_07015.curvature_perturbed_triaxial_iff`.

---

### 3. Spectral cutoff `[0, L(L + 1)]` and missing `α ≠ β` hypothesis in Theorem 3.1 (`main.tex:138–148`)

* **Compiled source statement (`main.tex:138–148`)**: For $L \in \mathbb{N}$ and $\alpha, \beta \in \mathbb{R}$, Theorem 3.1 considers all $\Lambda(\epsilon) \in \mathrm{spec}(-\Delta_{g_\epsilon}) \cap [0, L(L+1)]$, states $\Lambda(\epsilon) = l(l+1) + \lambda_1\epsilon + O(\epsilon^2)$ for $l = 0, \dots, L$ and $m = -l, \dots, l$, and asserts without assuming $\alpha \neq \beta$ that each $\Lambda(\epsilon)$ has multiplicity $2$ for $m \neq 0$ and multiplicity $1$ for $m = 0$.
* **Discrepancies**:
  1. *Upper cutoff `[0, L(L + 1)]`*: Eigenvalues perturbing upward from $L(L+1)$ (when $\lambda_1(L, m) > 0$) lie strictly above $L(L+1)$ for all small $\epsilon > 0$, so intersecting $\mathrm{spec}(-\Delta_{g_\epsilon})$ with $[0, L(L+1)]$ excludes them; an $O(\epsilon)$-adjusted cutoff $[0, L(L+1) + C\epsilon + C\epsilon^2]$ (equivalently indexing $0 \leq i < (L+1)^2$) is required to capture the full $l \leq L$ cluster.
  2. *Multiplicity assertion when $\alpha = \beta$*: When $\alpha = \beta$, $E_{1+\alpha\epsilon, 1+\alpha\epsilon, 1+\alpha\epsilon}$ is a round sphere of radius $1 + \alpha\epsilon$, so its degree-$l$ eigenspace has multiplicity $2l + 1$ rather than splitting into multiplicities $1$ and $2$ (cf. Eswarathasan–Kolokolnikov 2021, *IMA J. Appl. Math.*, DOI `10.1093/imamat/hxab045`, Theorem 2, which assumes $\alpha \neq \beta$).
* **Lean counterexamples**:
  * `Papers.arxiv_2201_07015.counterexample_perturb_cutoff` ([`Biaxial.lean`](Papers/arxiv_2201_07015/Biaxial.lean)): at $L = 1$, $(\alpha, \beta) = (-1, -1)$, and every $0 < \epsilon < 1$, $\lambda_1(E_{1-\epsilon,1-\epsilon,1-\epsilon}) = 2(1-\epsilon)^{-2} \notin [0, 2]$.
  * `Papers.arxiv_2201_07015.counterexample_perturb_cutoff_strict` ([`Biaxial.lean`](Papers/arxiv_2201_07015/Biaxial.lean)): at $L = 1$ and strictly biaxial $(\alpha, \beta) = (-2, -3)$ ($\alpha \neq \beta$), for every $0 < \epsilon < 1/4$, $K_{\min} > 1$ forces $\lambda_1(E_{1-2\epsilon,1-2\epsilon,1-3\epsilon}) > 2 \notin [0, 2]$.
  * `Papers.arxiv_2201_07015.counterexample_perturb_multiplicity_eq` ([`Biaxial.lean`](Papers/arxiv_2201_07015/Biaxial.lean)): at $(\alpha, \beta) = (-1, -1)$ and every $0 < \epsilon < 1$, $\lambda_1 = \lambda_2 = \lambda_3$ gives multiplicity $3$ for the $l = 1$ eigenvalue.
* **Amended Lean theorem**: `Papers.arxiv_2201_07015.perturb_biaxial_spectrum` ([`Biaxial.lean`](Papers/arxiv_2201_07015/Biaxial.lean)) uses the $(L + 1)^2$-dimensional cutoff band $[0, L(L + 1) + C\epsilon + C\epsilon^2]$ and assumes `α ≠ β` for the `(2, 1)` multiplicity split and strict band separation.

---

### 4. Spectral window `[l(l + 1) - 2l, l(l + 1) + 2l]` at `l = 1` in Theorem 3.2 (`main.tex:180–186`)

* **Compiled source statement (`main.tex:180–186`)**: For $L \in \mathbb{N}$ and $(\alpha, \beta, \gamma) \neq (0, 0, 0)$, Theorem 3.2 considers $\Lambda(\epsilon) \in \mathrm{spec}(-\Delta_{g_\epsilon}) \cap [l(l+1) - 2l, l(l+1) + 2l]$ and asserts $\Lambda(\epsilon) = l(l+1) + \lambda_1\epsilon + \mathcal{O}(\epsilon^2)$, where $\lambda_1$ ranges over the $2l + 1$ eigenvalues of the four tridiagonal blocks $M_{\cos,e}, M_{\sin,e}, M_{\cos,o}, M_{\sin,o}$.
* **Note**: For $l = 1$ (notice also that `1 ≤ l` is intended since $2\gamma$ / denominator $(2l - 1)$ targets $l \geq 1$), $[l(l+1) - 2l, l(l+1) + 2l] = [0, 4]$. Every ellipsoid metric has lowest eigenvalue $\lambda_0(g_\epsilon) = 0 \in [0, 4]$ (coming from constant eigenfunctions, $l = 0$), which cannot equal $2 + \mu\epsilon + \mathcal{O}(\epsilon^2)$ as $\epsilon \to 0^+$ when all eigenvalues $\mu$ of the $l = 1$ blocks are nonzero (or strictly positive). Indexing the $l$-th cluster directly via variational eigenvalues $\lambda_{l^2 + j}(g_\epsilon)$ ($0 \leq j < 2l + 1$, $1 \leq l \leq L$) matches the $2l + 1$ eigenvalues of `triaxialEigenvalues α β γ l` cleanly.
* **Lean counterexample**: `Papers.arxiv_2201_07015.counterexample_trispec_cutoff` ([`Triaxial.lean`](Papers/arxiv_2201_07015/Triaxial.lean)) proves that for $(\alpha, \beta, \gamma) = (-1, -2, -3)$, every proposed $\epsilon_0 > 0$ and remainder constant $K \in \mathbb{R}$ admit $\epsilon \in (0, \min(\epsilon_0, 1/4))$ with $\lambda_0(g_\epsilon) = 0 \in [0, 4]$ yet $K\epsilon^2 < |\lambda_0(g_\epsilon) - (2 + \mu\epsilon)|$ for every $\mu \in \mathrm{triaxialEigenvalues}\,(-1)\,(-2)\,(-3)\,1$ (all of which satisfy $\mu > 0$).
* **Amended Lean theorem**: `Papers.arxiv_2201_07015.trispec_perturbed_spectrum` ([`Triaxial.lean`](Papers/arxiv_2201_07015/Triaxial.lean)).

---

### Minor Typographic and Reference Notes (Statements Valid)

The following typographical details in `main.tex` do not invalidate the stated theorems or lemmas and are handled accurately in the Lean formalization:

* `main.tex:161, 171` (proofs of Lemmas 3.1.1 and 3.1.2): the references to Eq. (6) and Eq. (7) are swapped, and line `171` writes $0 > \alpha > \beta$, omitting the case $\alpha = 0 > \beta$ from Eq. (6); `eabb_laplaceEigenvalue_ge_sphere` covers $\alpha = 0 > \beta$ as well.
* `main.tex:270`: the index range for $-\psi_p$ prints $p = 1, \dots, k - 1$, omitting $p = 0$ (which appears as $\psi_0$ in $M_{\cos,o}$, $M_{\sin,o}$, and line `424`).
* `main.tex:308, 312`: the coefficient factor $\frac{2 l^2 (l+1)^2}{(2l-1)(2l+3)}$ is duplicated onto the $\gamma$ term instead of $\frac{l(l+1)}{(2l-1)(2l+3)}$ (contrast lines `260–261`).
* `main.tex:398`: prints $l = 3\text{ or }4$ in place of $l = 2\text{ or }3$ (contrast line `390`).
* `main.tex:424, 459`: print $(l^2 + + 8)$ instead of $(l^2 + l + 8)$.
* `main.tex:441`: prints $(3\alpha + \beta)$ instead of $(\alpha + \beta)$ in the formula for $4\psi_p^2 / (\phi_p \phi_{p+1})$ ($p > 0$), contrast line `300`.
* `main.tex:449`: prints $b_\psi$ instead of $\psi_p$.
* `main.tex:472`: prints $(l - 2)(l - 2)(l + 2)(l + 3)$ instead of $(l - 2)(l - 1)(l + 2)(l + 3)$.
