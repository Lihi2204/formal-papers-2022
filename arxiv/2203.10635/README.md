# `arXiv:2203.10635`: Extendable Orthogonal Sets of Integral Vectors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of
Fernando Chamizo and Jorge Jiménez Urroz, *Extendable orthogonal sets of integral vectors*
(`arXiv:2203.10635`, `main.tex`).

## Formalization Notes

All results are formalized for Fernando Chamizo and Jorge Jiménez Urroz,
*Extendable orthogonal sets of integral vectors* (`arXiv:2203.10635`,
`main.tex`), inside `namespace Papers.arxiv_2203_10635` under
standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). Two statements in the compiled
source require a nonemptiness hypothesis because empty source collections make the universal
quantifier in the definition of $\mathcal{C}_d(n_1, n_2)$ hold vacuously; both are documented
below with compiling Lean counterexamples and sharp repaired characterizations under standard Lean
axioms.

### 1. Empty $\mathcal{O}_d(N, d - 1)$ vacuity in Corollary 2.6

1. **Source location**: Corollary 2.6 (`main.tex`, lines 298–307):
   *"If $d$ is odd then $\mathcal{C}_d(d-1, d) = \{n^2 : n \in \mathbb{Z}^+\}$."*
2. **Counterexample explanation**:
   In `main.tex` lines 109–120 (`Papers.arxiv_2203_10635.extendableNormSet`), a positive integer
   $N$ belongs to $\mathcal{C}_d(n_1, n_2)$ iff every $\mathcal{S} \in \mathcal{O}_d(N, n_1)$
   extends to some $\mathcal{S}' \in \mathcal{O}_d(N, n_2)$. Whenever
   $\mathcal{O}_d(N, d - 1) = \emptyset$, this condition holds vacuously even when $N$ is not a
   square. For $d = 3$ and $N = 3$, the collection $\mathcal{O}_3(3, 1)$ is nonempty (containing
   $\{(1, 1, 1)\}$), whereas every vector in $\mathbb{Z}^3$ of squared norm $3$ has entries in
   $\{\pm 1\}$, forcing any two such vectors to have odd dot product ($\pm 1 \pm 1 \pm 1 \ne 0$).
   Hence $\mathcal{O}_3(3, 2) = \emptyset$ and $3 \in \mathcal{C}_3(2, 3)$, even though $3$ is not
   a square.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2203_10635/CodimensionOne.lean`):
   - `Papers.arxiv_2203_10635.erratum_orthogonalIntSet_three_three_two_eq_empty`:
     `orthogonalIntSet 3 3 2 = ∅`.
   - `Papers.arxiv_2203_10635.erratum_three_mem_extendableNormSet_three_two_three`:
     `3 ∈ extendableNormSet 3 2 3 ∧ ¬ IsSquare 3 ∧ (orthogonalIntSet 3 3 1).Nonempty`.
   - `Papers.arxiv_2203_10635.erratum_extendableNormSet_pred_self_of_odd_disproof`:
     `¬ (∀ d : ℕ, Odd d → extendableNormSet d (d - 1) d = {N : ℕ | 0 < N ∧ IsSquare N})`.
4. **Sharp amended theorems under standard Lean axioms**
   (`Papers/arxiv_2203_10635/CodimensionOne.lean`):
   - `Papers.arxiv_2203_10635.extendableNormSet_pred_self_of_odd`:
     `extendableNormSet d (d - 1) d = {N : ℕ | 0 < N ∧ (IsSquare N ∨ orthogonalIntSet d N (d - 1) = ∅)}`.
   - `Papers.arxiv_2203_10635.extendableNormSet_pred_self_of_odd_nonempty`:
     `{N ∈ extendableNormSet d (d - 1) d | (orthogonalIntSet d N (d - 1)).Nonempty} = {N : ℕ | 0 < N ∧ IsSquare N}`.
   - `Papers.arxiv_2203_10635.mem_extendableNormSet_pred_self_of_odd_iff`: pointwise equivalence
     when `(orthogonalIntSet d N (d - 1)).Nonempty`.

### 2. Empty $\mathcal{O}_3(N, 1)$ and $\mathcal{O}_3(N, 2)$ vacuity in Theorem 4.3

1. **Source location**: Theorem 4.3 (`main.tex`, lines 519–522):
   *"We have $\mathcal{C}_3(1, 2) \supset \mathcal{C}_3(1, 3) = \mathcal{C}_3(2, 3) = \{n^2 : n \in \mathbb{Z}^+\}$."*
2. **Counterexample explanation**:
   As above, empty $\mathcal{O}_3(N, n_1)$ places non-squares vacuously inside
   $\mathcal{C}_3(n_1, 3)$:
   - At $N = 7$: every sum of three integer squares satisfies $x^2 + y^2 + z^2 \not\equiv 7 \pmod{8}$,
     so $\mathcal{O}_3(7, 1) = \emptyset$. Therefore $7 \in \mathcal{C}_3(1, 3)$ even though $7$ is
     not a square, separating $\mathcal{C}_3(1, 3)$ from $\{n^2 : n \in \mathbb{Z}^+\}$.
   - At $N = 3$: $\{(1, 1, 1)\} \in \mathcal{O}_3(3, 1)$ cannot be extended to size $2$ because
     $\mathcal{O}_3(3, 2) = \emptyset$, so $3 \notin \mathcal{C}_3(1, 3)$ while
     $3 \in \mathcal{C}_3(2, 3)$ vacuously, separating $\mathcal{C}_3(1, 3)$ from
     $\mathcal{C}_3(2, 3)$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2203_10635/DimensionThree.lean`):
   - `Papers.arxiv_2203_10635.erratum_orthogonalIntSet_three_seven_one_eq_empty`:
     `orthogonalIntSet 3 7 1 = ∅`.
   - `Papers.arxiv_2203_10635.erratum_seven_mem_extendableNormSet_three_one_three`:
     `7 ∈ extendableNormSet 3 1 3 ∧ ¬ IsSquare 7`.
   - `Papers.arxiv_2203_10635.erratum_extendableNormSet_three_one_three_ne_squares`:
     `extendableNormSet 3 1 3 ≠ {N : ℕ | 0 < N ∧ IsSquare N}`.
   - `Papers.arxiv_2203_10635.erratum_extendableNormSet_three_one_three_ne_two_three`:
     `extendableNormSet 3 1 3 ≠ extendableNormSet 3 2 3`.
   - `Papers.arxiv_2203_10635.erratum_case3sq_disproof`:
     `¬ (extendableNormSet 3 1 3 = extendableNormSet 3 2 3 ∧ extendableNormSet 3 2 3 = {N : ℕ | 0 < N ∧ IsSquare N})`.
4. **Sharp amended theorems under standard Lean axioms**
   (`Papers/arxiv_2203_10635/DimensionThree.lean`):
   - `Papers.arxiv_2203_10635.extendableNormSet_three_one_three_subset_one_two`:
     `extendableNormSet 3 1 3 ⊆ extendableNormSet 3 1 2`.
   - `Papers.arxiv_2203_10635.isSquare_subset_extendableNormSet_three_one_three`:
     `{N : ℕ | 0 < N ∧ IsSquare N} ⊆ extendableNormSet 3 1 3`.
   - `Papers.arxiv_2203_10635.extendableNormSet_three_one_three`:
     `extendableNormSet 3 1 3 = {N : ℕ | 0 < N ∧ (IsSquare N ∨ orthogonalIntSet 3 N 1 = ∅)}`.
   - `Papers.arxiv_2203_10635.extendableNormSet_three_one_three_nonempty` and
     `Papers.arxiv_2203_10635.extendableNormSet_three_two_three_nonempty`: equality with
     `{N : ℕ | 0 < N ∧ IsSquare N}` upon intersecting with nonemptiness of
     $\mathcal{O}_3(N, 1)$ and $\mathcal{O}_3(N, 2)$, respectively.

### Clarificatory Convention Notes

- **Positivity convention $0 < N$ (Proposition 6.6, `main.tex` line 878)**
  (`Papers/arxiv_2203_10635/Clifford.lean`): Throughout the paper, $\mathcal{O}_d(N, n)$ and
  $\mathcal{C}_d(n_1, n_2)$ are studied for $N \in \mathbb{Z}^+$. In
  `Papers.arxiv_2203_10635.cliforth` and `Papers.arxiv_2203_10635.cliforth_left`, the standing
  hypothesis `0 < N` is stated explicitly so that the orthogonal images
  $\mathbf{e}\mathbf{e}_{\vec{v}}$ are nonzero and pairwise distinct when $n_0 \ge 2$ (for $N = 0$,
  $\mathbf{e} = 0$ collapses all products to $0$, giving cardinality $1$ rather than $n_0$ when
  $n_0 \ge 2$).
- **Matrix $C(\vec{x})$ column vs. row convention (`main.tex` lines 695–713)**
  (`Papers/arxiv_2203_10635/Octonions.lean`): With Chamizo and Jiménez Urroz's explicit matrix
  `octMulMatrix x`, the matrix-vector product `octMulMatrix x *ᵥ y` equals $\vec{x}\vec{y}$
  (`octVecEquiv_octMulMatrix_mulVec`), so column $j$ of $C(\vec{x})$ represents
  $\vec{x}\mathbf{u}_j$, while row $0$ is $\vec{x}^* = (x_0, -x_1, \dots, -x_7)$ and row $j$
  is column $j$ of $C(\vec{x})^T = C(\vec{x}^*)$. Both rows and columns are orthogonal
  (`octMulMatrix_mul_transpose`, `octMulMatrix_transpose_mul`).
- **Matrix $A = (A_1 \mid A_2)$ at $n = 5$ (`main.tex` lines 1014–1035)**
  (`Papers/arxiv_2203_10635/Clifford.lean`): In the canonical ordered basis $\{\mathbf{e}_{\vec{a}}\}$
  satisfying Equation (6.2) ($\mathbf{e}_{\vec{a}}\mathbf{e}_{\vec{b}} =
  S(\vec{a},\vec{b})\mathbf{e}_{\vec{a}+\vec{b}}$), the explicit $5 \times 16$ matrix
  `cliffordFiveMatrix` computes the coordinates of left multiplication
  $\mathbf{e}_{\vec{v}}\mathbf{e}$ (`evenCliffordCoordEquiv_cliffordFiveVec_mul`), or equivalently
  right multiplication in the sign-reversed basis
  $\mathbf{e}'_{\vec{a}} = (-1)^{s(\vec{a})}\mathbf{e}_{\vec{a}}$. Both left and right
  multiplication yield sets in $\mathcal{O}_{2^{n-1}}(N, n_0)$ (`cliforth`, `cliforth_left`).

## Source & Attribution

- **Title**: *Extendable orthogonal sets of integral vectors*
- **Author(s)**: Fernando Chamizo, Jorge Jiménez Urroz
- **Copyright**: Copyright © 2022 Fernando Chamizo, Jorge Jiménez Urroz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10635 (`arXiv:2203.10635v1`, v1); DOI: https://doi.org/10.1007/s40687-022-00357-9; *Research in the Mathematical Sciences*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: all paper-specific declarations live inside `namespace Papers.arxiv_2203_10635`.
- **Conjectures**:
  - `Papers.arxiv_2203_10635.FourDimExtendableConjecture` (Conjecture 1.2, the
    Lacalle–Gatti conjecture for $d = 4$) is proved unconditionally
    (`Papers.arxiv_2203_10635.fourDimExtendableConjecture_true`).
  - `Papers.arxiv_2203_10635.FourDvdExtendableConjecture` (the $4 \mid d$ extension conjecture,
    `main.tex` lines 664–666) is defined as a `Prop` predicate (`def FourDvdExtendableConjecture:
    Prop`), neither asserted nor assumed anywhere.
- **Statement discrepancies**: two statements in the source (Corollary 2.6 and
  Theorem 4.3) omit a nonemptiness condition when $\mathcal{O}_d(N, n_1) = \emptyset$; see
  `## Formalization Notes` for compiling Lean counterexamples and sharp repaired
  characterizations under standard Lean axioms.

## Module Inventory

| Module | Role & Source Sections |
|:--- |:--- |
| `PaperLib.NumberTheory.QuadraticForm.LipschitzQuaternion` | Reusable prerequisite: functoriality of `ℍ[R]`, Lipschitz subring `ℍ[ℤ]`, `8`-element unit group, homogeneous parity, dyadic congruences mod `2, 4, 8`, and sign-flip parity |
| `Papers.arxiv_2203_10635.Defs` | `intVecToEuclidean`, `orthogonalIntSet`, `extendableNormSet`, `HasExtendableOrthoBasis` (Problem 1.1), `FourDimExtendableConjecture`, `FourDvdExtendableConjecture`, signed permutations, embeddings, $d = 2$ case, Section 1 witnesses (`35`, `49`, `117`, `126`) |
| `Papers.arxiv_2203_10635.CodimensionOne` | Proposition 2.1, Corollary 2.2, $d = 3$ Diophantine identity, Proposition 2.3, Corollary 2.4, Proposition 2.5, sharp repaired Corollary 2.6 and counterexample |
| `Papers.arxiv_2203_10635.Quaternions` | `vecToQuat`/`vec4ToQuat`, Lemma 3.1, Lemma 3.2, Lemma 3.3, `IsPrimitive`, Proposition 3.4 (Cremona–Spira representation), Proposition 3.5 |
| `Papers.arxiv_2203_10635.Clifford` | Even Clifford algebra `CliffordAlgebra.even (TauCeti.realCliffordForm 0 n)`, Equation (6.2), Lemma 6.7, Proposition 6.6, $\mathcal{E}_3 \simeq_{\mathbb{R}} \mathbb{H}[\mathbb{R}]$, $n = 5$ matrix $A = (A_1 \mid A_2)$, $\mathcal{C}_{16}(1, 5) = \mathbb{Z}^+$ |
| `Papers.arxiv_2203_10635.DimensionThree` | Proposition 4.1, Corollary 4.2, sharp repaired Theorem 4.3 and counterexamples, strictness witnesses `N = 18, 98` |
| `Papers.arxiv_2203_10635.DimensionFour` | $n_1 = 1, 2, 3$ extensions in $d = 4$, Theorem 5.1, `fourDimExtendableConjecture_true`, $N = 126$ basis witness, $4$-block constructions |
| `Papers.arxiv_2203_10635.Octonions` | $4k + 2$ obstruction (Proposition 6.1), octonion matrix $C(\vec{x})$ and equivalence with `TauCeti.CayleyDickson ℍ[R]`, $d = 8$ (Proposition 6.2) and Corollary 6.3, $7$D cross product (Equation (6.1), Proposition 6.4) & witnesses (`5184`, `361`), $8$D ternary cross product (Proposition 6.5) & witness (`3600`) |
| `Papers.arxiv_2203_10635` | Umbrella export (`Papers/arxiv_2203_10635.lean`) |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2203_10635
lake exe axioms --module Papers.arxiv_2203_10635
```
