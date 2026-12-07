# On the Number of Certain Galois Extensions of Local Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Da-sheng Wei and Chun-gang Ji, *On the number of certain Galois extensions of local fields* (`arXiv:2207.06575v1`).

## Formalization Notes

The notes below record two mathematical discrepancies in the compiled preprint Da-sheng Wei and Chun-gang Ji, *On the number of certain Galois extensions of local fields*, `arXiv:2207.06575v1` (`main.tex`), together with the corresponding Lean 4 counterexamples and amended theorems proved under standard Lean axioms.

---

### 1. Count of `Ab(3)` and `S₃`-Extensions for `p = 3` When `μ₃ ⊂ F`

- **Source location**: `main.tex` (`arXiv:2207.06575v1`), Section 1, Theorem 1.1(2) (line 103) and Section 3, proof of Theorem 1.1(2) (lines 205–209).
- **Source statement**: For a finite extension $F / \mathbb{Q}_3$ of degree $m = [F : \mathbb{Q}_3]$ containing the $3$-rd roots of unity ($\mu_3 \subset F$), Section 3 (line 206) writes $|Ab(3)| = 4$, and Theorem 1.1(2) (line 103) and Section 3 (line 209) state
  $$\nu(F, S_3) = 3^{m+1} - 3 = 3 q^e - 3.$$
- **Mathematical analysis**: The value $|Ab(3)| = 4$ holds in the tamely ramified case $p \neq 3$, $\mu_3 \subset F$, where $|F^\times / (F^\times)^3| = 9$. When $p = 3$ and $\mu_3 \subset F$, however, $|\mu_3(F)| = 3$ and the normalized valuation of $3$ is $e = e(F / \mathbb{Q}_3) \ge 1$, so $|F^\times / (F^\times)^3| = 3 \cdot |\mu_3(F)| \cdot q^e = 9 q^e = 3^{m+2}$. By local class field theory, the number of index-$3$ subgroups of $F^\times / (F^\times)^3 \cong (\mathbb{Z}/3\mathbb{Z})^{m+2}$ is
  $$|Ab(3)| = \frac{3^{m+2} - 1}{2} = \frac{9 q^e - 1}{2}.$$
  Combining this with Krasner's formula $|M(3)| = 9 q^e - 5$ and Lemma 3 ($|M(3)| = |Ab(3)| + 3\nu(F, S_3)$) yields
  $$\nu(F, S_3) = \frac{3^{m+1} - 3}{2} = \frac{3 q^e - 3}{2}.$$
- **Verified Lean counterexample**: `Papers.arxiv_2207_06575.cyclotomicThree_erratum_counterexample` in `Papers/arxiv-2207.06575/DegreeThree.lean` instantiates $L = \mathbb{Q}_3(\zeta_3)$ (`CyclotomicField 3 ℚ_[3]`) with its canonical nonarchimedean local-field structure over $\mathbb{Q}_3$, proving $\mu_3 \subset L$, $[L : \mathbb{Q}_3] = 2$, $|Ab(3)| = 40 \neq 4$, and $\nu(L, S_3) = 12 \neq 24 = 3^{2+1} - 3$.
- **Amended Lean theorems**:
  - `Papers.arxiv_2207_06575.abelianExtensionCount_three_of_padicThree_of_exists_isPrimitiveRoot` (`Papers/arxiv-2207.06575/AbelianCount.lean`)
  - `Papers.arxiv_2207_06575.galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot`, `galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot_qe`, and `galoisExtensionCount_permThree_of_padicThree` (`Papers/arxiv-2207.06575/DegreeThree.lean`).

---

### 2. Count of `D₈`- and `S₄`-Extensions for `p = 2` When `μ₄ ⊈ F`, `m` Is Even, and `f = 1`

- **Source location**: `main.tex` (`arXiv:2207.06575v1`), Section 1, Theorem 1.2(2) (lines 115–118) and Section 4, Proposition 4.3 and its proof (lines 307–312 and 334–350; note also line 349 writes `$n$ is even` for `$m$ is even`).
- **Source statement**: For $p = 2$, the proof of Proposition 4.3 (lines 335–337), citing M. Yamagishi, *On the number of Galois $p$-extensions of a local field*, Proc. Amer. Math. Soc. **123** (1995), 2373–2380, Theorem 2.2, states
  $$\nu(F, D_8) = \begin{cases} q^e (q^e - 1)(4 q^e - 1) & \text{if } \mu_4 \subset F \text{ or } (\mu_4 \not\subseteq F \text{ and } m \text{ is even and } f = 1), \\ q^e (2 q^e - 1)^2 & \text{otherwise},\end{cases}$$
  and deduces in Theorem 1.2(2) (lines 115–118) and Proposition 4.3 (lines 308–311) that
  $$\nu(F, S_4) = \begin{cases} 0 & \text{if } \mu_3 \subset F, \\ 2^{2m+1} - 1 & \text{if } \mu_4 \not\subseteq F \text{ and } m \text{ is even and } f = 1, \\ 2^{2m} - 1 & \text{otherwise}.\end{cases}$$
- **Mathematical analysis**: Over a dyadic local field $F / \mathbb{Q}_2$ with $\mu_4 \not\subset F$, the extra Demushkin-invariant distinction when $[F : \mathbb{Q}_2]$ is even (corresponding to $(-1, -1)_F = +1$) in Yamagishi (1995, Theorem 2.2) governs quaternion $Q_8$-extensions rather than dihedral $D_8$-extensions. A pair $(c, W)$ consisting of a nonzero square class $c \in V = F^\times / (F^\times)^2$ and a $2$-dimensional $\mathbb{F}_2$-subspace $W \subset V$ containing $c$ lifts to $q^e$ distinct $D_8$-extensions of $F$ if and only if $W \perp (c + [-1])$ under the Hilbert symbol bilinear form $B$ on $V$. Because $B(c, c) = B(c, [-1])$ gives $B(c, c + [-1]) = 0$ for every $c \in V$, when $[-1] \neq 0$ ($\mu_4 \not\subset F$) there are $2 q^e - 1$ admissible subspaces for $c = [-1]$ and $q^e - 1$ admissible subspaces for each of the $4 q^e - 2$ classes $c \notin \{0, [-1]\}$, giving $(2 q^e - 1) + (4 q^e - 2)(q^e - 1) = (2 q^e - 1)^2$ admissible pairs and hence
  $$\nu(F, D_8) = q^e (2 q^e - 1)^2 \quad \text{whenever } \mu_4 \not\subset F,$$
  independently of the parity of $m$ and the inertia degree $f$. Consequently, $(|M(4)| - |Ab(4)|)/4 - \nu(F, D_8) = 4(q^{2e} - 1)/3$ holds in both the $\mu_4 \subset F$ and $\mu_4 \not\subset F$ cases, and for **every** finite extension $F / \mathbb{Q}_2$,
  $$\nu(F, S_4) = \begin{cases} 0 & \text{if } \mu_3 \subset F, \\ 2^{2m} - 1 & \text{if } \mu_3 \not\subset F,\end{cases}$$
  in agreement with A. Weil, *Exercices dyadiques*, Invent. Math. **27** (1974), 1–22.
- **Verified Lean counterexample**: `Papers.arxiv_2207_06575.ratPadicSqrtNegTwo_erratum_counterexample` in `Papers/arxiv-2207.06575/SymmetricFourCount.lean` instantiates $L = \mathbb{Q}_2(\sqrt{-2})$ (`TauCeti.RatPadicSqrtNegTwo`), proving $\mu_4 \not\subset L$, $\mu_3 \not\subset L$, $m = [L : \mathbb{Q}_2] = 2$ (even), $f = [k_L : \mathbb{F}_2] = 1$, $e = 2$, $q = 2$, $\nu(L, D_8) = 196 \neq 180 = q^e(q^e - 1)(4 q^e - 1)$, and $\nu(L, S_4) = 15 \neq 31 = 2^{2m+1} - 1$.
- **Amended Lean theorems**:
  - `Papers.arxiv_2207_06575.galoisExtensionCount_dihedralFour_of_not_isPrimitiveRoot` (`Papers/arxiv-2207.06575/DihedralCount.lean`)
  - `Papers.arxiv_2207_06575.galoisExtensionCount_permFour_of_padicTwo_of_not_isPrimitiveRoot`, `galoisExtensionCount_permFour_of_padicTwo`, and `galoisExtensionCount_permFour` (`Papers/arxiv-2207.06575/SymmetricFourCount.lean`).

## Source & Attribution

- **Title**: *On the number of certain Galois extensions of local fields*
- **Author(s)**: Da-sheng Wei, Chun-gang Ji (metadata: Chungan Ji, Dasheng Wei)
- **Copyright**: Copyright © 2022 Da-sheng Wei, Chun-gang Ji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.06575 (`arXiv:2207.06575v1`, `arXiv:2207.06575`); arXiv math.NT (2022-07-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, remark, and example in the compiled source `main.tex` (`arXiv:2207.06575v1`) is formalized inside `namespace Papers.arxiv_2207_06575` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses.

For a prime $p$ and a finite extension $F / \mathbb{Q}_p$ of degree $m = [F : \mathbb{Q}_p]$, absolute ramification index $e$, residue degree $f = [k : \mathbb{F}_p]$, and residue cardinality $q = p^f$, let $\nu(F, G)$ (`galoisExtensionCount F G`) denote the number of Galois intermediate fields of $\mathrm{SeparableClosure}(F) / F$ with Galois group isomorphic to $G$:

- **Degrees $n \ge 5$ (Lemma 1)**: $\nu(F, S_n) = \nu(F, A_n) = 0$ for every nonarchimedean local field $F$, via solvability of finite local Galois groups and non-solvability of $A_n$ and $S_n$ for $n \ge 5$.
- **Galois closure fiber counting (Lemmas 2–3)**: classifying transitive permutation subgroups of $S_3$ and $S_4$ and counting core-free subgroups of index $3$ and $4$ gives $|M(3)| = |Ab(3)| + 3\nu(F, S_3)$ and $|M(4)| = |Ab(4)| + 4\nu(F, D_8) + 4\nu(F, A_4) + 4\nu(F, S_4)$.
- **Counting $S_3$-extensions (Theorem 1.1 & Section 3)**:
  - For $p \neq 3$: $\nu(F, S_3) = 0$ if $\mu_3 \subset F$, and $\nu(F, S_3) = 1$ if $\mu_3 \not\subset F$.
  - For $p = 3$: $\nu(F, S_3) = (3^{m+1} - 3)/2$ if $\mu_3 \subset F$ (repaired from $3^{m+1} - 3$; see `## Formalization Notes`), and $\nu(F, S_3) = 3^m + (3^{m+1} - 3)/2 = (5 \cdot 3^m - 3)/2$ if $\mu_3 \not\subset F$.
- **Counting $A_4$- and $S_4$-extensions (Theorem 1.2, Propositions 4.1–4.3, & Section 4 Remark)**:
  - For $p \ge 3$: $\nu(F, S_4) = \nu(F, A_4) = 0$.
  - For $p = 2$: $\nu(F, A_4) = 4(2^{2m} - 1)/3$ if $\mu_3 \subset F$ and $(2^{2m} - 1)/3$ if $\mu_3 \not\subset F$; $\nu(F, S_4) = 0$ if $\mu_3 \subset F$ and $2^{2m} - 1$ if $\mu_3 \not\subset F$ (repaired in the $\mu_4 \not\subset F$, $m$ even, $f = 1$ case; see `## Formalization Notes`).
- **Base-field specializations $F = \mathbb{Q}_p$ (Example 5.1)**: explicit evaluations of $\nu(\mathbb{Q}_p, S_3)$, $\nu(\mathbb{Q}_p, A_4)$, $\nu(\mathbb{Q}_p, S_4)$, and $\nu(\mathbb{Q}_p, S_n) = \nu(\mathbb{Q}_p, A_n) = 0$ ($n \ge 5$).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2207.06575.lean` | Top-level umbrella re-exporting all paper modules |
| `Papers/arxiv-2207.06575/Notation.lean` | `extensionSet`, `abelianExtensionSet`, `galoisExtensionSet`, `galoisExtensionCount`, finiteness, $q^e = p^m$ and $f e = m$, Lemma 1 ($n \ge 5$), and Lemma 2 (Galois closure and normal core) |
| `Papers/arxiv-2207.06575/GroupSubgroups.lean` | Core-free subgroup counts, transitive subgroups of $S_3$ and $S_4$, and subgroup/quotient structure of $S_3$, $D_8$, $A_4$, and $S_4$ |
| `Papers/arxiv-2207.06575/GaloisClosureCount.lean` | Galois closure surjectivity, fiber cardinalities, and Lemma 3 counting identities for $M(3)$ and $M(4)$ |
| `Papers/arxiv-2207.06575/AbelianCount.lean` | Local class field theory bijection with index-$n$ subgroups of $F^\times / (F^\times)^n$ and exact formulas for $|Ab(3)|$ and $|Ab(4)|$ |
| `Papers/arxiv-2207.06575/EisensteinMassCount.lean` | Serre mass-formula integrations giving $|M(3)|$ ($p \neq 3$ and $p = 3$) and $|M(4)| = 16 q^{3e} - 4 q^{2e} - 5$ ($p = 2$) |
| `Papers/arxiv-2207.06575/DegreeThree.lean` | Proof of Theorem 1.1 ($\nu(F, S_3)$ for $p \neq 3$ and $p = 3$) and the `CyclotomicField 3 ℚ_[3]` counterexample |
| `Papers/arxiv-2207.06575/AlternatingFourDescent.lean` | Unique cubic subfield of an $A_4$-extension and Galois descent $(F'^\times / (F'^\times)^2)^{G'} = F^\times / (F^\times)^2$ |
| `Papers/arxiv-2207.06575/AlternatingFourCount.lean` | Proofs of Proposition 4.1 ($p \ge 3$ vanishing) and Proposition 4.2 ($\nu(F, A_4)$ and $A_4 \times \mathbb{Z}/2\mathbb{Z}$ counts for $p = 2$) |
| `Papers/arxiv-2207.06575/DihedralStructure.lean` | Canonical subfields of $D_8$-extensions and Hilbert-symbol admissibility of $(c, W)$ pairs |
| `Papers/arxiv-2207.06575/DihedralConstruction.lean` | Explicit construction of $D_8$-extensions over biquadratic subfields from norm equations |
| `Papers/arxiv-2207.06575/DihedralCount.lean` | Fiber parametrization and exact formulas for $\nu(F, D_8)$ over dyadic local fields |
| `Papers/arxiv-2207.06575/SymmetricFourCount.lean` | Proof of Proposition 4.3 ($\nu(F, S_4)$ for $p = 2$), Section 4 Remark ($S_4 / V_4 \cong S_3$), Theorem 1.2 assembly, and the `RatPadicSqrtNegTwo` counterexample |
| `Papers/arxiv-2207.06575/PadicExamples.lean` | Primitive $3$-rd root criterion in $\mathbb{Q}_p$, Example 5.1(1)–(4), and concrete dyadic field witnesses |
