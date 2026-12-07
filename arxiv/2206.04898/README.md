# Quasi Yamabe Solitons on 3-Dimensional Contact Metric Manifolds with $Q\varphi=\varphi Q$ (`arXiv:2206.04898v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, identity, lemma, and main theorem in V. Venkatesha and H. Aruna Kumara, *Quasi Yamabe Solitons on 3-Dimensional Contact Metric Manifolds with $Q\varphi=\varphi Q$*, `arXiv:2206.04898v2` (Communications in Mathematics 30 (2022), no. 1, DOI `10.46298/cm.9695`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized theorems or conjectures.

## Formalization Notes

The items below document statement discrepancies and proof subtleties in `484.tex` (`arXiv:2206.04898v2`, DOI `10.46298/cm.9695`) discovered during formalization, each backed by a formal counterexample and/or adjusted formulation in `Papers/arxiv_2206_04898/` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Constant-Scalar Remark (`Remark 3.3`, `484.tex:231-233`) Fails for Finite $m$

- **Source statement** (`484.tex:231-233`):
  > *It is easy to seen that, the conclusion in Theorem 1.2 still holds if we replace compactness by constant scalar.*
- **Source proof note** (`484.tex:218-221`):
  Combining Equation (10) (`484.tex:107`, `Ric(ξ, Df) = (tr l) (ξ f)`) and Equation (19) (`484.tex:165`, `Ric(ξ, Df) = -2(ξ r) + (2(r - λ)/m)(ξ f)`) when `r` is constant gives
  `(2(r - λ)/m - tr l)(ξ f) = 0`, rather than `(4(r - λ)/m - tr l)(ξ f) = 0` (`484.tex:220`). Consequently, when `tr l = 2(r - λ)/m`, the algebraic equation vanishes identically and does not force `ξ f = 0`. On a compact manifold (Theorem 1.2), scalar curvature constancy gives `r = λ` and the compact ODE / gradient argument still closes Theorem 1.2, whereas in the non-compact constant-scalar setting an explicit non-flat, non-constant solution exists.
- **Formal counterexample** (`Papers.arxiv_2206_04898.counterexample_remark_upperHemisphere` in `Papers/arxiv_2206_04898/Witnesses.lean`):
  Let $U = \{p \in S^3 \mid p_0 > 0\}$ (`upperHemisphereS3`) be the connected open upper hemisphere of the unit 3-sphere equipped with the restricted canonical Sasakian structure (`upperHemisphereSasakian`). Then $U$ is a connected 3-dimensional contact metric manifold satisfying $Q\varphi = \varphi Q$ and constant scalar curvature $r = 6$ (with $\mathrm{tr}\,l = 2$, $r = 3\,\mathrm{tr}\,l$). The smooth potential $f(p) = -\log p_0$ (`upperHemispherePotential`) satisfies the quasi Yamabe gradient soliton equation $\mathrm{Hess}\,f = (r - 5)g + 1^{-1} df \otimes df$ ($\lambda = 5$, $m = 1$), yet $U$ is non-flat ($R \neq 0$) and $f$ is non-constant.
- **Adjusted formulation** (`Papers/arxiv_2206_04898/MainTheorems.lean`):
  - `Papers.arxiv_2206_04898.remark_yamabeGradientSoliton`: in the $m = \infty$ Yamabe gradient case, Remark 3.3 holds unconditionally on any connected 3-dimensional contact metric manifold with $Q\varphi = \varphi Q$ and constant scalar curvature.
  - `Papers.arxiv_2206_04898.remark_repaired_quasiYamabeGradientSoliton`: for finite $m \neq 0$, the conclusion ($M$ is flat or $f$ is constant) holds under the sharp additional hypothesis that at each point $\mathrm{tr}\,l = 0 \lor \mathrm{tr}\,l \neq \frac{2(r - \lambda)}{m} \lor r \neq 3\,\mathrm{tr}\,l$.

### 2. Theorem 1.2 (`484.tex:65-67`) Requires Gradient Soliton (or Additional Hypotheses for Finite $m \neq 0$)

- **Source statement** (`484.tex:65-67`):
  Theorem 1.2 omits the word "gradient" in its statement, though Section 3.2 (`484.tex:187-229`) assumes a gradient soliton $V = Df$ with potential $f$ throughout (Equations (18)–(24), `484.tex:164-216`), and Section 1 (`484.tex:57`) defines triviality only for gradient solitons.
- **Formal counterexample for non-gradient $m = \infty$** (`Papers.arxiv_2206_04898.counterexample_theorem_1_2_nonGradient_yamabeSoliton_stdSphere` in `Papers/arxiv_2206_04898/Witnesses.lean`):
  On the compact connected 3-dimensional Sasakian sphere `(S³, stdSphereSasakianStructure 1)` (which satisfies $Q\varphi = \varphi Q$), the Reeb vector field $V = \xi$ with $\lambda = 6$ is a non-zero Killing Yamabe soliton ($\frac{1}{2}\mathcal{L}_\xi g = 0 = (r - 6)g$), while $S^3$ is non-flat ($R \neq 0$).
- **Repaired / faithful formalizations** (`Papers/arxiv_2206_04898/MainTheorems.lean`):
  - Gradient cases (`m ≠ 0` and `m = ∞`): `Papers.arxiv_2206_04898.theorem_1_2_quasiYamabeGradientSoliton` and `Papers.arxiv_2206_04898.theorem_1_2_yamabeGradientSoliton`.
  - Non-gradient finite `m ≠ 0` cases: `Papers.arxiv_2206_04898.theorem_1_2_nonGradient_constScalar` (compact constant scalar curvature) and `Papers.arxiv_2206_04898.theorem_1_2_nonGradient_collinear` (collinear with $\xi$).

### 3. Theorem 1.1 (`484.tex:61-63`) Finite-$m$ Case Has Inconsistent Hypotheses

- **Source statement and proof note** (`484.tex:61-63`, `484.tex:111-159`):
  Theorem 1.1 splits into Case (i) $m = \infty$ (Yamabe soliton) and Case (ii) finite $m \neq 0$ (quasi Yamabe soliton) with a non-zero soliton vector field $V$ pointwise collinear with $\xi$.
- **Formal consequence** (`Papers/arxiv_2206_04898/MainTheorems.lean`):
  In the finite-$m$ case (`m ≠ 0`), `Papers.arxiv_2206_04898.eq_zero_of_isQuasiYamabeSoliton_collinear_ξ` proves that pointwise collinearity with $\xi$ forces $V = 0$ identically (combining the trace of Eq. (13), `484.tex:122`, with Eq. (14), `484.tex:126`, when $\xi \sigma = 0$). Consequently, the hypotheses of `Papers.arxiv_2206_04898.theorem_1_1_quasiYamabeSoliton` (requiring both `IsQuasiYamabeSoliton` with `m ≠ 0`, collinearity with $\xi$, and $V \neq 0$) are mutually inconsistent, so the finite-$m$ branch holds vacuously.
- **Non-vacuous $m = \infty$ branch** (`Papers/arxiv_2206_04898/MainTheorems.lean`, `Papers/arxiv_2206_04898/Witnesses.lean`):
  Non-zero solutions occur exclusively in the $m = \infty$ Yamabe soliton case, formalized non-vacuously in `Papers.arxiv_2206_04898.theorem_1_1_yamabeSoliton` and witnessed on the unit Sasakian 3-sphere by `Papers.arxiv_2206_04898.witness_theorem_1_1_stdSphere`.

### 4. Implicit Manifold and Parameter Conventions Made Explicit

- In accordance with standard differential-geometric conventions left implicit in `484.tex:61-67, 231-233`, the Lean statements make explicit the standing manifold hypotheses `[T2Space M]`, `[IsManifold I ∞ M]`, `[PreconnectedSpace M]` (required for global constancy conclusions such as constant $\sigma$, constant $\mathrm{tr}\,l$, and constant potential $f$), `[I.Boundaryless]` (for closed compact manifolds in Theorem 1.2 and Huang–Li integration by parts), and `m ≠ 0` (guarding $1/m$ in `IsQuasiYamabeSoliton` and `IsQuasiYamabeGradientSoliton`, `484.tex:51, 55`).

## Source & Attribution

- **Title**: *Quasi Yamabe Solitons on 3-Dimensional Contact Metric Manifolds with $Q\varphi=\varphi Q$*
- **Author(s)**: V. Venkatesha, H. Aruna Kumara
- **Copyright**: Copyright © 2022 V. Venkatesha, H. Aruna Kumara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.04898 (`arXiv:2206.04898v2`); DOI: https://doi.org/10.46298/cm.9695; Communications in Mathematics, Volume 30 (2022), Issue 1 (September 19, 2022) cm:9695
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Highlights

All definitions, intermediate identities, cited prerequisites (Blair's `div(φh)` identity, Blair–Koufogiorgos–Sharma 3D curvature formulas and constancy of `tr l`, and Huang–Li scalar curvature constancy on compact boundaryless manifolds of dimension `≥ 3`), and both main theorems are proved completely in Lean 4 under standard Lean axioms:

- **Theorem 1.1 (`484.tex:61-63`)**:
  - `theorem_1_1_yamabeSoliton`: on a connected 3-dimensional contact metric manifold with `Q φ = φ Q`, a Yamabe soliton (`m = ∞`) with non-zero soliton vector field `V` pointwise collinear with `ξ` satisfies `V = c • ξ` (`c ≠ 0` constant), constant scalar curvature, Sasakian structure, and `IsKillingField I V`.
  - `eq_zero_of_isQuasiYamabeSoliton_collinear_ξ` and `theorem_1_1_quasiYamabeSoliton`: in the finite `m ≠ 0` case, collinearity with `ξ` forces `V = 0` (so `theorem_1_1_quasiYamabeSoliton` has inconsistent hypotheses and holds vacuously), and non-zero solutions occur only in the `m = ∞` Yamabe soliton limit; see [Formalization Notes](#formalization-notes).
- **Theorem 1.2 (`484.tex:65-67`)**:
  - `theorem_1_2_quasiYamabeGradientSoliton` (`m ≠ 0`) and `theorem_1_2_yamabeGradientSoliton` (`m = ∞`): a compact boundaryless connected 3-dimensional contact metric manifold with `Q φ = φ Q` admitting a quasi Yamabe gradient (or Yamabe gradient) soliton is either flat (`R = 0`) or trivial (`f` constant).
  - `theorem_1_2_nonGradient_constScalar` and `theorem_1_2_nonGradient_collinear`: vanishing (`V = 0`) for finite-`m` non-gradient solitons under constant scalar curvature (when compact) or collinearity with `ξ`.
  - `counterexample_theorem_1_2_nonGradient_yamabeSoliton_stdSphere`: shows why the gradient hypothesis cannot be omitted in the `m = ∞` limit (`(S³, ξ, λ = 6)` is a compact non-flat Sasakian manifold with `V = ξ ≠ 0`); see [Formalization Notes](#formalization-notes).
- **Constant-Scalar Remark (`Remark 3.3`, `484.tex:231-233`)**:
  - `remark_yamabeGradientSoliton` proves Remark 3.3 unconditionally in the `m = ∞` gradient case.
  - `counterexample_remark_upperHemisphere` refutes Remark 3.3 for finite `m` on the connected open upper hemisphere `U = {p ∈ S³ | 0 < p₀}` with potential `f(p) = -log p₀`, `λ = 5`, `m = 1` (`r = 6`, `tr l = 2`), and `remark_repaired_quasiYamabeGradientSoliton` gives the sharp amended statement excluding `tr l = 2(r - λ)/m ∧ r = 3 tr l ≠ 0`; see [Formalization Notes](#formalization-notes).
- **Non-Vacuity Witnesses (`Witnesses.lean`)**:
  - `witness_theorem_1_1_stdSphere`, `witness_theorem_1_2_stdSphere`, and `witness_isQuasiYamabeSoliton_upperHemisphere` verify joint satisfiability of all hypotheses of Theorems 1.1 and 1.2 on `(S³, stdSphereSasakianStructure 1)` and non-collapse of `IsQuasiYamabeSoliton` on `upperHemisphereS3`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2206_04898/Definitions.lean` | `IsYamabeSoliton`, `IsYamabeGradientSoliton`, `IsQuasiYamabeSoliton`, `IsQuasiYamabeGradientSoliton`, `hOp`, `lOp`, `RicciCommutesPhi` |
| `Papers/arxiv_2206_04898/ContactPreliminaries.lean` | General contact metric identities (`∇ξ`, `hOp` symmetry/traces, `tr l = (n - 1) - tr(h²)`, `3D` `K`-contact ⇒ Sasakian, Blair's `div(φh)` identity) |
| `Papers/arxiv_2206_04898/CurvatureThreeDim.lean` | 3D curvature/Ricci decompositions Eqs. (8)–(10) (`484.tex:100-108`) and Lemma 3.2 (constancy of `tr l`, `ξ(r) = 0`, flatness when `tr l = 0`) |
| `Papers/arxiv_2206_04898/QuasiYamabeGradient.lean` | Lemma 3.1 Eqs. (18)–(19) (`484.tex:161-167`), Huang–Li scalar curvature constancy on compact boundaryless manifolds (`dim ≥ 3`), and compact non-gradient triviality |
| `Papers/arxiv_2206_04898/MainTheorems.lean` | `h = (1/2) 𝓛_ξ φ`, Theorem 1.1, Theorem 1.2, and repaired Remark 3.3 |
| `Papers/arxiv_2206_04898/Witnesses.lean` | Non-vacuity witnesses on `S³` / `upperHemisphereS3` and counterexamples on `S³` / `upperHemisphereS3` |
| [Formalization Notes](#formalization-notes) | Detailed formalization notes and adjusted formulations |
