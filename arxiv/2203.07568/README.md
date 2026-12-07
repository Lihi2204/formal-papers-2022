# Formalization of `arXiv:2203.07568`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Huanyin Chen and Marjan Sheibani, *"The g-Drazin invertibility in a Banach algebra"* (`arXiv:2203.07568v1`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on notation slips and substantive statement repairs observed while formalizing the compiled source (`main.tex`, `arXiv:2203.07568v1`) of Huanyin Chen and Marjan Sheibani, *"The g-Drazin invertibility in a Banach algebra"*. While Section 2 and Corollary 3.5 hold as stated, the remaining 10 theorems and corollaries in Sections 3 and 4 omit a required spectral-idempotent g-Drazin invertibility hypothesis and are false as literally stated; below we document each minimal hypothesis repair alongside machine-checked counterexamples refuting the unamended statements. All amended statements and accompanying counterexamples are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Domain/Codomain Swap in Block Operator Matrix Setup (`main.tex:86`)

- **Source location**: Section 1 (`main.tex:86`).
- **Source statement**: Defines $M = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$ on $X \oplus Y$ with $A \in \mathcal{L}(X)$, $B \in \mathcal{L}(X, Y)$, $C \in \mathcal{L}(Y, X)$, and $D \in \mathcal{L}(Y)$.
- **Note**: For $M$ to act as a bounded linear operator on $X \oplus Y$ and for products such as $BC \in \mathcal{L}(X)$ (`main.tex:774–1032`) to be well-typed, the off-diagonal blocks must map in the opposite directions, namely $B \in \mathcal{L}(Y, X)$ and $C \in \mathcal{L}(X, Y)$.
- **Formalization**: `Papers.arxiv_2203_07568.blockOpMatrix` in `Papers/arxiv_2203_07568/OperatorMatrices.lean` uses `B : Y →L[𝕜] X` and `C : X →L[𝕜] Y`. (Similarly, the anti-triangular matrix $\begin{pmatrix} a & b \\ 1 & 0 \end{pmatrix}$ written in the abstract and Section 2 introduction at `main.tex:43–44, 94–95` corresponds to $\begin{pmatrix} a & 1 \\ b & 0 \end{pmatrix}$ in `main.tex:59–61` and all statements of Section 2.)

---

### 2. Omitted Hypothesis $(a b)^{\pi} a \in \mathcal{A}^d$ (and Dual $b (a b)^{\pi} \in \mathcal{A}^d$) in Section 3 (`main.tex:651, 716, 722, 764`)

- **Source locations**: Section 3, Theorem 3.1 (`main.tex:651`), Corollary 3.2 (`main.tex:716`), Theorem 3.3 (`main.tex:722`), and Corollary 3.4 (`main.tex:764`).
- **Source statements**:
  - Theorem 3.1 assumes $a, b, a b \in \mathcal{A}^d$, $a b^2 = 0$, $(a b)^{\pi} a (a b)^d = 0$, and $(a b)^{\pi} a b a = 0$, concluding $a + b \in \mathcal{A}^d$.
  - Theorem 3.3 assumes $a, b, a b \in \mathcal{A}^d$, $a b^2 = 0$, and $(a b)^{\pi} a^2 b a = 0$, concluding $a + b \in \mathcal{A}^d$.
  - Corollaries 3.2 and 3.4 state the dual results with $a^2 b = 0$ and right-multiplied $(a b)^{\pi}$.
- **Note**: In the proof of Theorem 3.1 (`main.tex:693`), the paper applies Corollary 2.7 to $N = \begin{pmatrix} (a b)^{\pi} a & 1 \\ (a b)^{\pi} a b & 0 \end{pmatrix}$, which requires $(a b)^{\pi} a \in \mathcal{A}^d$. Likewise, in the proof of Theorem 3.3 (`main.tex:746–747`), the paper applies Theorem 2.6 to $H = \begin{pmatrix} a & 1 \\ a b & 0 \end{pmatrix}$, whose hypotheses (`main.tex:575`) explicitly include $(a b)^{\pi} a \in \mathcal{A}^d$. Without $(a b)^{\pi} a \in \mathcal{A}^d$ (respectively $b (a b)^{\pi} \in \mathcal{A}^d$ in the opposite-algebra corollaries), $a + b$ need not be g-Drazin invertible. (By contrast, Corollary 3.5 at `main.tex:768` holds without any additional hypothesis because $a^2 b a = 0$ allows applying Corollary 2.7 directly to $\begin{pmatrix} a & 1 \\ a b & 0 \end{pmatrix}$.)
- **Counterexample & Formalization**:
  - `Papers.arxiv_2203_07568.exists_counterexample_theorem_3_1_and_3_3` and `Papers.arxiv_2203_07568.exists_counterexample_corollary_3_2_and_3_4` in `Papers/arxiv_2203_07568/Counterexamples.lean` construct explicit bounded linear operators $a, b$ on $\ell^\infty(\mathbb{Z}, \mathbb{C}) \times \ell^\infty(\mathbb{N}, \mathbb{C})$ (and in its opposite algebra) with $a \in \mathcal{A}^d$, $b^2 = 0$, and $(a b)^2 = a b$ (so $a, b, a b \in \mathcal{A}^d$) satisfying all equational hypotheses of Theorems 3.1 and 3.3 (respectively Corollaries 3.2 and 3.4), while $a + b$ has nonzero eigenvalues accumulating at $0$ and therefore $a + b \notin \mathcal{A}^d$.
  - `Papers.arxiv_2203_07568.theorem_3_1`, `corollary_3_2`, `theorem_3_3`, and `corollary_3_4` in `Papers/arxiv_2203_07568/AdditiveProperties.lean` include the explicit hypothesis `IsGDrazinInvertible (gDrazinSpectralIdempotent (a * b) * a)` (and its dual `IsGDrazinInvertible (b * gDrazinSpectralIdempotent (a * b))`), while `corollary_3_5` formalizes Corollary 3.5 directly with no extra hypothesis.

---

### 3. Omitted Hypothesis $(BC)^{\pi} A \in \mathcal{L}(X)^d$ in Theorems 4.1 and 4.3 and Corollaries 4.2 and 4.4 (`main.tex:776, 849, 863, 950`)

- **Source locations**: Section 4, Theorem 4.1 (`main.tex:776`), Corollary 4.2 (`main.tex:849`), Theorem 4.3 (`main.tex:863`), and Corollary 4.4 (`main.tex:950`).
- **Source statements**: Under the standing assumption $A \in \mathcal{L}(X)^d$, $D \in \mathcal{L}(Y)^d$, and $BC \in \mathcal{L}(X)^d$ (`main.tex:774`), Theorems 4.1 and 4.3 and Corollaries 4.2 and 4.4 conclude that $M = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$ is g-Drazin invertible from equational annihilation hypotheses alone.
- **Note**: The proofs (`main.tex:847, 948`) apply Theorems 3.3 and 3.1 to $M = P + Q$ with $P = \begin{pmatrix} A & B \\ 0 & D \end{pmatrix}$ and $Q = \begin{pmatrix} 0 & 0 \\ C & 0 \end{pmatrix}$, where $(P Q)^{\pi} P = \begin{pmatrix} (BC)^{\pi} A & (BC)^{\pi} B \\ 0 & D \end{pmatrix}$. Requiring $(P Q)^{\pi} P \in \mathcal{L}(X \oplus Y)^d$ requires $(BC)^{\pi} A \in \mathcal{L}(X)^d$.
- **Counterexample & Formalization**:
  - `Papers.arxiv_2203_07568.exists_counterexample_section_4_1_to_4_4` in `Papers/arxiv_2203_07568/Counterexamples.lean` constructs bounded operators $A \in \mathcal{L}(X)^d$ (the invertible bilateral right shift on $X$), $B \in \mathcal{L}(Y, X)$ (zero-extension), $C \in \mathcal{L}(X, Y)$ (restriction to $\mathbb{N}$), and $D = 0 \in \mathcal{L}(Y)^d$ on $X = \ell^\infty(\mathbb{Z}, \mathbb{C})$ and $Y = \ell^\infty(\mathbb{N}, \mathbb{C})$ with $CB = I_Y$ and $(BC)^2 = BC$ satisfying every equational condition of Theorems 4.1 and 4.3 and Corollaries 4.2 and 4.4, while $M \notin \mathcal{L}(X \times Y)^d$.
  - `Papers.arxiv_2203_07568.theorem_4_1`, `corollary_4_2`, `theorem_4_3`, and `corollary_4_4` in `Papers/arxiv_2203_07568/OperatorMatrices.lean` include `IsGDrazinInvertible (gDrazinSpectralIdempotent (B.comp C) * A)`.

---

### 4. Omitted Hypothesis $A - A B (CB)^d C \in \mathcal{L}(X)^d$ in Theorem 4.5 and Corollary 4.6 (`main.tex:964, 1030`)

- **Source locations**: Section 4, Theorem 4.5 (`main.tex:964`) and Corollary 4.6 (`main.tex:1030`).
- **Source statements**: Under $A \in \mathcal{L}(X)^d$, $D \in \mathcal{L}(Y)^d$, and $BC \in \mathcal{L}(X)^d$, Theorem 4.5 and Corollary 4.6 conclude $M \in \mathcal{L}(X \oplus Y)^d$ from $(CB)^{\pi} C A B C = 0$, $A (BC)^{\pi} A B C = 0$, and $A B D = C B D = 0$ (or $B D C = B D^2 = 0$).
- **Note**: In `main.tex:1015–1026`, the paper splits $M = P + Q$ with $P = \begin{pmatrix} A & 0 \\ C & 0 \end{pmatrix}$ and $Q = \begin{pmatrix} 0 & B \\ 0 & D \end{pmatrix}$, obtaining $(P Q)^{\pi} P = \begin{pmatrix} A - A B (CB)^d C & 0 \\ (CB)^{\pi} C & 0 \end{pmatrix}$ (note also the minor typo $Q^{\pi} P^2 Q P = 0$ on `main.tex:1026` for $(P Q)^{\pi} P^2 Q P = 0$ computed on `main.tex:994–1025`). Applying Theorem 3.3 requires $(P Q)^{\pi} P \in \mathcal{L}(X \oplus Y)^d$, i.e., $A - A B (CB)^d C \in \mathcal{L}(X)^d$.
- **Counterexample & Formalization**:
  - `Papers.arxiv_2203_07568.exists_counterexample_theorem_4_5_and_corollary_4_6` in `Papers/arxiv_2203_07568/Counterexamples.lean` constructs bounded operators $(A, B, C, 0)$ over $X = \ell^\infty(\mathbb{Z}, \mathbb{C})$ and $Y = \ell^\infty(\mathbb{N}, \mathbb{C})$ with $A$ the invertible bilateral right shift, $D = 0$, $CB = I_Y$, and $(BC)^2 = BC$ satisfying all equational conditions of Theorem 4.5 and Corollary 4.6, while $M \notin \mathcal{L}(X \times Y)^d$.
  - `Papers.arxiv_2203_07568.theorem_4_5` and `corollary_4_6` in `Papers/arxiv_2203_07568/OperatorMatrices.lean` include `IsGDrazinInvertible (A - A.comp (B.comp ((gDrazinInverse (C.comp B)).comp C)))`.

## Source & Attribution

- **Title**: *The g-Drazin invertibility in a Banach algebra*
- **Author(s)**: Huanyin Chen, Marjan Sheibani
- **Copyright**: Copyright © 2022 Huanyin Chen, Marjan Sheibani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.07568 (`arXiv:2203.07568v1`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, lemma, and corollary in Sections 2–4 (`Lemma 2.1` through `Corollary 4.6`) of `main.tex` (`arXiv:2203.07568v1`) is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- Section 2 (`Lemma 2.1` through `Corollary 2.8`) and `Corollary 3.5` match (and generalize to complete normed unital rings) the compiled source statements directly. For the remaining 10 theorems and corollaries in Sections 3 and 4 (`Theorems 3.1, 3.3, 4.1, 4.3, 4.5` and `Corollaries 3.2, 3.4, 4.2, 4.4, 4.6`), the literal source statements omit a required spectral-idempotent g-Drazin invertibility hypothesis (such as $(a b)^{\pi} a \in \mathcal{A}^d$ or its block-operator analogues); these substantive statement repairs—together with the Section 1 block-operator domain/codomain swap—are documented in `## Formalization Notes` and backed by machine-checked counterexamples refuting the unamended statements.

## Paper-to-Lean Inventory

| Source label (`main.tex`) | Summary | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 2, Lemma 2.1 (`main.tex:99–100`) | Additive formula $(a + b)^d = \sum_{i=0}^\infty b^i b^\pi (a^d)^{i+1} + \sum_{i=0}^\infty (b^d)^{i+1} a^i a^\pi$ when $a b = 0$ | `Papers.arxiv_2203_07568.lemma_2_1`, `PaperLib.Analysis.Spectral.GeneralizedDrazin.BlockDecomposition` |
| Section 2, Theorem 2.2 (`main.tex:102–122`) | Equivalence of g-Drazin invertibility for $\begin{pmatrix} a & 1 \\ b & 0 \end{pmatrix}$, $\begin{pmatrix} b^\pi a & 1 \\ b^\pi b & 0 \end{pmatrix}$, and $\begin{pmatrix} a b^\pi & 1 \\ b b^\pi & 0 \end{pmatrix}$ | `Papers.arxiv_2203_07568.theorem_2_2`, `isGDrazinInvertible_antiTriangular_iff_spectral` |
| Section 2, Corollary 2.3 (`main.tex:486–491`) | Anti-triangular g-Drazin invertibility under $b^\pi a b^d = 0$, $a b b^\pi = b^\pi b a$ | `Papers.arxiv_2203_07568.corollary_2_3` |
| Section 2, Corollary 2.4 (`main.tex:502–507`) | Anti-triangular g-Drazin invertibility under $b^\pi a b^d = 0$, $b^\pi a b = b^\pi b a$ | `Papers.arxiv_2203_07568.corollary_2_4` |
| Section 2, Corollary 2.5 (`main.tex:517–522`) | Anti-triangular g-Drazin invertibility under $b^\pi a b^d = 0$, $(b^\pi a)^d b^\pi a b = 0$, $b^\pi a b (b^\pi a)^\pi = 0$ | `Papers.arxiv_2203_07568.corollary_2_5` |
| Section 2, Theorem 2.6 (`main.tex:575–580`) | Anti-triangular g-Drazin invertibility under $b^\pi (a b^2) = 0$ and $b^\pi (a b a) = 0$ | `Papers.arxiv_2203_07568.theorem_2_6` |
| Section 2, Corollary 2.7 (`main.tex:630–635`) | Anti-triangular g-Drazin invertibility under $a b^2 = 0$ and $a b a = 0$ | `Papers.arxiv_2203_07568.corollary_2_7` |
| Section 2, Corollary 2.8 (`main.tex:639–644`) | Anti-triangular g-Drazin invertibility under $b^\pi a b = 0$ | `Papers.arxiv_2203_07568.corollary_2_8` |
| Section 3, Theorem 3.1 (`main.tex:651`) | Additive $a + b \in \mathcal{A}^d$ under $a b^2 = 0$, $(a b)^\pi a (a b)^d = 0$, $(a b)^\pi (a b a) = 0$, $(a b)^\pi a \in \mathcal{A}^d$ | `Papers.arxiv_2203_07568.theorem_3_1`, `exists_counterexample_theorem_3_1_and_3_3` |
| Section 3, Corollary 3.2 (`main.tex:716–717`) | Dual additive criterion via $\mathcal{A}^{\mathrm{op}}$ | `Papers.arxiv_2203_07568.corollary_3_2`, `exists_counterexample_corollary_3_2_and_3_4` |
| Section 3, Theorem 3.3 (`main.tex:722–723`) | Additive $a + b \in \mathcal{A}^d$ under $a b^2 = 0$, $(a b)^\pi (a^2 b a) = 0$, $(a b)^\pi a \in \mathcal{A}^d$ | `Papers.arxiv_2203_07568.theorem_3_3`, `exists_counterexample_theorem_3_1_and_3_3` |
| Section 3, Corollary 3.4 (`main.tex:764–765`) | Dual generalized additive criterion via $\mathcal{A}^{\mathrm{op}}$ | `Papers.arxiv_2203_07568.corollary_3_4`, `exists_counterexample_corollary_3_2_and_3_4` |
| Section 3, Corollary 3.5 (`main.tex:768–769`) | Specialization under $a b^2 = 0$ and $a^2 b a = 0$ | `Papers.arxiv_2203_07568.corollary_3_5` |
| Section 4, Theorem 4.1 (`main.tex:776`) | $2 \times 2$ block operator matrix g-Drazin invertibility under $(BC)^\pi A B C A = 0$, $(BC)^\pi A B C B = 0$, $D C A = 0$, $D C B = 0$, $(BC)^\pi A \in \mathcal{L}(X)^d$ | `Papers.arxiv_2203_07568.blockOpMatrix`, `Papers.arxiv_2203_07568.theorem_4_1`, `exists_counterexample_section_4_1_to_4_4` |
| Section 4, Corollary 4.2 (`main.tex:849`) | Block operator matrix variant with $B D C = 0$ and $B D^2 = 0$ | `Papers.arxiv_2203_07568.corollary_4_2`, `exists_counterexample_section_4_1_to_4_4` |
| Section 4, Theorem 4.3 (`main.tex:863`) | Block operator matrix criterion under $(BC)^\pi A (BC)^d = 0$, $(BC)^\pi B C A = 0$, $(BC)^\pi B C B = 0$, $D C A = 0$, $D C B = 0$, $(BC)^\pi A \in \mathcal{L}(X)^d$ | `Papers.arxiv_2203_07568.theorem_4_3`, `exists_counterexample_section_4_1_to_4_4` |
| Section 4, Corollary 4.4 (`main.tex:950`) | Block operator matrix variant with $B D C = 0$ and $B D^2 = 0$ | `Papers.arxiv_2203_07568.corollary_4_4`, `exists_counterexample_section_4_1_to_4_4` |
| Section 4, Theorem 4.5 (`main.tex:964`) | Block operator matrix criterion under $(CB)^\pi C A B C = 0$, $A (BC)^\pi A B C = 0$, $A B D = 0$, $C B D = 0$, $A - A B (CB)^d C \in \mathcal{L}(X)^d$ | `Papers.arxiv_2203_07568.theorem_4_5`, `exists_counterexample_theorem_4_5_and_corollary_4_6` |
| Section 4, Corollary 4.6 (`main.tex:1030–1031`) | Block operator matrix variant with $B D C = 0$ and $B D^2 = 0$ | `Papers.arxiv_2203_07568.corollary_4_6`, `exists_counterexample_theorem_4_5_and_corollary_4_6` |

## Reusable Infrastructure

- `PaperLib.Analysis.Spectral.GeneralizedDrazin.BanachAlgebra`: elementwise generalized Drazin inverse predicate `IsGDrazinInverseOf`, invertibility predicate `IsGDrazinInvertible`, uniqueness `gDrazinInverse`, spectral idempotent `gDrazinSpectralIdempotent`, Cline's formula (`isGDrazinInvertible_mul_comm`), square equivalence (`isGDrazinInvertible_sq_iff`), and orthogonal sum formula.
- `PaperLib.Analysis.Spectral.GeneralizedDrazin.BlockDecomposition`: Peirce-corner criteria (`IsGDrazinInvertible.corner_of_mul_one_sub_eq_zero`, `isGDrazinInvertible_of_idempotent_mul_one_sub_eq_zero`), orthogonal and quadratic-annihilating additive theorems (`IsGDrazinInvertible.add_of_mul_eq_zero`, `gDrazinInverse_add_of_mul_eq_zero`, `IsGDrazinInvertible.add_of_mul_sq_eq_zero_of_mul_mul_eq_zero`), and opposite-algebra API (`MulOpposite.isGDrazinInvertible_op_iff`).
