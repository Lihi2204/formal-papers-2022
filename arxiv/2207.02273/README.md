# A Cohomological Study of Modified Rota–Baxter Algebras (`arXiv:2207.02273v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Apurba Das, *A cohomological study of modified Rota-Baxter algebras* (`arXiv:2207.02273v1`), built on `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

The notes below record statement and proof-formula discrepancies identified while formalizing Apurba Das, *A cohomological study of modified Rota-Baxter algebras* (`arXiv:2207.02273v1`, source file `main.tex`), together with formal Lean counterexamples under standard Lean axioms and amended formulations used in the downstream formalization.

---

### 1. Even-cardinality term in the comparison map $\Psi^n$ (Section 3, `main.tex:590–599`, `arXiv:2207.02273v1`)

#### Source statement
In the Proposition of Section 3 (`main.tex:590–599`), the maps $\Psi^n : C^n(A, M) \to C^n(A_R, \widetilde{M})$ ($n \ge 1$) are written as
$$\Psi^n(f)(a_1, \dots, a_n) = f(R(a_1), \dots, R(a_n)) - \sum_{\substack{1 \le i_1 < \dots < i_r \le n \\ r \text{ odd}}} (-\kappa)^{\frac{r-1}{2}} S \circ f(\dots) - \sum_{\substack{1 \le i_1 < \dots < i_r \le n \\ r \text{ even}}} (-\kappa)^{\frac{r}{2} + 1} S \circ f(\dots).$$

#### Discrepancy and formal counterexample
For nonempty even-cardinality subsets ($r \ge 2$ even), including $S \circ$ and the shifted sign/exponent $-(-\kappa)^{\frac{r}{2} + 1}$ prevents $\Psi^\bullet$ from commuting with the Hochschild differentials $\delta_{\mathrm{Hoch}}$ and $\widetilde{\delta}_{\mathrm{Hoch}}$. Note that the preprint's own explicit $2$-cocycle equation later in the same section (`main.tex:628–630`) omits $S \circ$ on the degree-$2$ even term and writes $+\chi(R(a), R(b)) - \kappa\,\chi(a, b) - R(\chi(R(a), b) + \chi(a, R(b)))$, matching the amended formula below.

In [`Papers/arxiv_2207_02273/Cohomology.lean`](Papers/arxiv_2207_02273/Cohomology.lean), the literal preprint display is defined as `Papers.arxiv_2207_02273.psiMapLit`, and `Papers.arxiv_2207_02273.psiMapLit_not_cochainMap_rat` proves under standard Lean axioms that on the weight-$(-1)$ modified Rota–Baxter algebra $(\mathbb{Q}, \mathrm{id}_{\mathbb{Q}})$ with its adjoint bimodule and $f = \mathrm{id}_{\mathbb{Q}} \in C^1(\mathbb{Q}, \mathbb{Q})$,
$$\widetilde{\delta}_{\mathrm{Hoch}}^1\bigl(\Psi_{\mathrm{lit}}^1(f)\bigr) \neq \Psi_{\mathrm{lit}}^2\bigl(\delta_{\mathrm{Hoch}}^1(f)\bigr).$$
Explicitly, $\Psi_{\mathrm{lit}}^1(f) = 0$, whereas $\bigl(\Psi_{\mathrm{lit}}^2(\delta_{\mathrm{Hoch}}^1(f))\bigr)(1, 1) = -2 \neq 0$.

#### Formalization
Replacing the even-cardinality term by $(-\kappa)^{r/2} f(\dots)$ (including $r = 0$, without composing with $S$),
$$\Psi^n(f)(a_1, \dots, a_n) = \sum_{\substack{I \subseteq \{1,\dots,n\} \\ |I| \text{ even}}} (-\kappa)^{|I|/2} f(\dots) - \sum_{\substack{I \subseteq \{1,\dots,n\} \\ |I| \text{ odd}}} (-\kappa)^{(|I|-1)/2} S\bigl(f(\dots)\bigr),$$
defined as `Papers.arxiv_2207_02273.psiMap` in [`Papers/arxiv_2207_02273/Hochschild.lean`](Papers/arxiv_2207_02273/Hochschild.lean), yields $\widetilde{\delta}_{\mathrm{Hoch}}^n \circ \Psi^n = \Psi^{n+1} \circ \delta_{\mathrm{Hoch}}^n$ over any commutative ring $k$ (`Papers.arxiv_2207_02273.inducedHochschildDiff_psiMap`). This agrees with the paper's explicit $2$-cocycle characterization (`main.tex:628–630`) and supports all downstream cohomology, deformation, rigidity, Rota–Baxter comparison, and abelian-extension results.

---

### 2. Scaling of the cochain isomorphism $\Theta_n$ between Rota–Baxter and modified Rota–Baxter complexes (Section 3, `main.tex:707–711`, `arXiv:2207.02273v1`)

#### Source statement
In the proof of the second theorem of Section 3 (`main.tex:697–712`, specifically lines `707–711`), the map $\Theta_n : C^n_{\mathrm{RBA}}((A, P), (M, Q)) \to C^n_{\mathrm{mRBA}}((A, R), (M, S))$ (for $R = \lambda\,\mathrm{id}_A + 2P$, $S = \lambda\,\mathrm{id}_M + 2Q$, $\kappa = -\lambda^2$) is defined by
$$\Theta_0(u) = \frac{u}{2} \quad (u \in M), \qquad \Theta_n(f, g) = (f, 2^{n-2} g) \quad (n \ge 1),$$
and claimed to satisfy $\delta_{\mathrm{mRBA}} \circ \Theta_n = \Theta_{n+1} \circ \delta_{\mathrm{RBA}}$ for all $n \ge 0$.

#### Discrepancy and formal counterexamples
Because $R = \lambda\,\mathrm{id}_A + 2P$ and $S = \lambda\,\mathrm{id}_M + 2Q$ give $\widetilde{\delta}_{\mathrm{Hoch}}^n = 2\,\overline{\delta}_{\mathrm{Hoch}}^n$ and $\Psi^n_{R, S} = 2^n \Phi^n_{P, Q}$, a map of the form $\Theta_0(u) = \alpha_0 u$ and $\Theta_n(f, g) = (\alpha_n f, \beta_n g)$ ($n \ge 1$) commutes with the differentials if and only if
$$\alpha_0 = \alpha_1 = \beta_1 \quad (n = 0), \qquad \alpha_n = \alpha_{n+1}, \; 2\beta_n = \beta_{n+1}, \; 2^n \alpha_n = \beta_{n+1} \quad (n \ge 1),$$
so $\alpha_0 = \alpha_n = c$ and $\beta_n = 2^{n-1} c$ ($n \ge 1$). With the literal choice $\alpha_0 = \tfrac{1}{2}$, $\alpha_n = 1$, $\beta_n = 2^{n-2}$, the cochain-map equation fails in two independent places:
1. At $n = 0$, the first component gives $\delta_{\mathrm{Hoch}}(u/2) = \tfrac{1}{2}\delta_{\mathrm{Hoch}}(u) \neq \delta_{\mathrm{Hoch}}(u)$ whenever $\delta_{\mathrm{Hoch}}(u) \neq 0$.
2. At every $n \ge 1$, the second component has $-\widetilde{\delta}_{\mathrm{Hoch}}(2^{n-2} g) - \Psi^n(f) = -2^{n-1}\overline{\delta}_{\mathrm{Hoch}}(g) - 2^n \Phi^n(f)$, whereas $\Theta_{n+1}(\delta_{\mathrm{RBA}}(f, g))_2 = -2^{n-1}\overline{\delta}_{\mathrm{Hoch}}(g) - 2^{n-1} \Phi^n(f)$, differing by a factor of $2$ in the $\Phi^n(f)$ term.

In [`Papers/arxiv_2207_02273/RotaBaxterBridge.lean`](Papers/arxiv_2207_02273/RotaBaxterBridge.lean), `Papers.arxiv_2207_02273.thetaMapLit` formalizes the literal formula, and two theorems refute it under standard Lean axioms:
- `Papers.arxiv_2207_02273.thetaMapLit_not_cochainMap_rat` (degree $n = 0$): on $M_2(\mathbb{Q})$ with $P = 0$ ($\lambda = 0$) and its adjoint bimodule, evaluating at $u = E_{01}$ and testing against $E_{10}$ gives $\tfrac{1}{2} \neq 1$ at the $(0, 0)$ matrix entry.
- `Papers.arxiv_2207_02273.thetaMapLit_not_cochainMap_deg_one_rat` (degree $n = 1$): on $(\mathbb{Q}, \mathrm{id}_{\mathbb{Q}})$ ($\lambda = -1$) with bimodule $(\mathbb{Q}, 0)$ and $(f, g) = (\mathrm{id}_{\mathbb{Q}}, 0)$, comparing the second component gives $-2 \neq -1$.

#### Formalization
Setting $\Theta_0(u) = u$ and $\Theta_n(f, g) = (f, 2^{n-1} g)$ for $n \ge 1$ (`Papers.arxiv_2207_02273.thetaLinearMap` in [`Papers/arxiv_2207_02273/RotaBaxterBridge.lean`](Papers/arxiv_2207_02273/RotaBaxterBridge.lean)) satisfies $\delta_{\mathrm{mRBA}}^n \circ \Theta_n = \Theta_{n+1} \circ \delta_{\mathrm{RBA}}^n$ over any commutative ring $k$ (`Papers.arxiv_2207_02273.mRBADiff_comp_thetaLinearMap`), and becomes a cochain isomorphism over any field of characteristic $0$ (`Papers.arxiv_2207_02273.thetaLinearEquiv`), yielding the theorem's claimed isomorphism $H^\bullet_{\mathrm{RBA}}((A, P), (M, Q)) \simeq H^\bullet_{\mathrm{mRBA}}((A, R), (M, S))$ (`Papers.arxiv_2207_02273.hrbaEquivHmRBA`).

## Source & Attribution

- **Title**: *A cohomological study of modified Rota-Baxter algebras*
- **Author(s)**: Apurba Das
- **Copyright**: Copyright © 2022 Apurba Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.02273 (`arXiv:2207.02273v1`, `main.tex`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, propositions, theorems, and remarks from Sections 1–5 (and the concluding modified Lie Rota–Baxter bridge) of `main.tex` (`arXiv:2207.02273v1`) are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no extra axioms, and no unproved conjecture assumptions.

Two formula discrepancies in Section 3 of `arXiv:2207.02273v1` (the even-cardinality term of $\Psi^n$ in `main.tex:590–599` and the degreewise $2$-power scaling of $\Theta_n$ in `main.tex:707–711`) are explicitly refuted on concrete counterexamples in Lean and repaired so that every downstream theorem holds in full; see `## Formalization Notes`.

Where the preprint imposes a characteristic-zero ground field globally, algebraic definitions and identities that do not invert $2$ or take linear sections are formalized over an arbitrary commutative ring (or semiring) $k$ and specialized to `[Field k] [CharZero k]` (or `[Field k]`) exactly where required (such as the $R = \lambda\,\mathrm{id} + 2P$ correspondence, the Rota–Baxter cohomology isomorphism, and section existence for abelian extensions).

## Module Map

- [`Papers/arxiv_2207_02273.lean`](Papers/arxiv_2207_02273/): root export module re-exporting all seven section modules.
- [`ModifiedRotaBaxter.lean`](Papers/arxiv_2207_02273/ModifiedRotaBaxter.lean): modified Rota–Baxter operators of weight $\kappa$, morphisms and equivalences, correspondence $R = \lambda\,\mathrm{id} + 2P$ with Rota–Baxter operators (`PaperLib.RingTheory.RotaBaxter.Basic`), weight-$-1$ graph characterization in $A \times A$, commutator Lie bridge, and concrete $k \times k$ and $M_2(k)$ witnesses.
- [`Bimodules.lean`](Papers/arxiv_2207_02273/Bimodules.lean): Rota–Baxter and modified Rota–Baxter bimodules, $S = \lambda\,\mathrm{id} + 2Q$ correspondence, direct sum and endomorphism bimodules, semidirect product $A \ltimes M$, induced associative algebra $A_R$, and induced $A_R$-bimodules $M_S$ and $\widetilde{M}$.
- [`Hochschild.lean`](Papers/arxiv_2207_02273/Hochschild.lean): Hochschild cochain spaces $C^n(A, M) \simeq \mathrm{Hom}_k(A^{\otimes n}, M)$, differentials $\delta_{\mathrm{Hoch}}$ and $\widetilde{\delta}_{\mathrm{Hoch}}$ with $\delta^2 = 0$, and the comparison map $\Psi^\bullet : C^\bullet(A, M) \to C^\bullet(A_R, \widetilde{M})$.
- [`Cohomology.lean`](Papers/arxiv_2207_02273/Cohomology.lean): cochain-map proof for $\Psi^\bullet$, counterexample `psiMapLit_not_cochainMap_rat` to the literal preprint formula, modified Rota–Baxter cochain complex $C^\bullet_{\mathrm{mRBA}}$ and cohomology $H^\bullet_{\mathrm{mRBA}}$, short exact sequence of cochain complexes, and induced long exact sequence in cohomology.
- [`RotaBaxterBridge.lean`](Papers/arxiv_2207_02273/RotaBaxterBridge.lean): induced Rota–Baxter algebra $A_P$ and bimodule $\overline{M}$, cochain map $\Phi^\bullet$, Rota–Baxter cohomology $H^\bullet_{\mathrm{RBA}}$, degreewise scaling identities $\widetilde{\delta}_{\mathrm{Hoch}}^n = 2\overline{\delta}_{\mathrm{Hoch}}^n$ and $\Psi^n = 2^n \Phi^n$, characteristic-zero isomorphism $H^\bullet_{\mathrm{RBA}} \simeq H^\bullet_{\mathrm{mRBA}}$, and counterexamples `thetaMapLit_not_cochainMap_rat` and `thetaMapLit_not_cochainMap_deg_one_rat`.
- [`Deformation.lean`](Papers/arxiv_2207_02273/Deformation.lean): formal one-parameter deformations over $k\llbracket t \rrbracket$ (`FormalSeriesModule`), equivalence of deformations, invariance of the infinitesimal $2$-cocycle cohomology class, rigidity from $H^2_{\mathrm{mRBA}}((A, R), (A, R)) = 0$, and concrete rigid/non-trivial deformation benchmarks.
- [`AbelianExtension.lean`](Papers/arxiv_2207_02273/AbelianExtension.lean): abelian extensions $0 \to (M, S) \to (E, U) \to (A, R) \to 0$, isomorphism invariance of section-induced bimodules, classification bijection $\mathrm{Ext}((A, R), (M, S)) \simeq H^2_{\mathrm{mRBA}}((A, R), (M, S))$, and a non-split dual-number abelian extension over $\mathbb{Q}$.
- `## Formalization Notes`: detailed documentation of the two Section 3 discrepancies, formal counterexamples, and repairs.
