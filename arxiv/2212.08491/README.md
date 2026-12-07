# A class of highly symmetric Archdeacon embeddings (`arXiv:2212.08491`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Simone Costa and Lorenzo Mella, *A class of highly symmetric Archdeacon embeddings* (`arXiv:2212.08491`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatizations and no open-conjecture hypotheses.

## Formalization Notes

The notes below record two missing or under-specified arithmetic hypotheses encountered when formalizing Simone Costa and Lorenzo Mella, *A class of highly symmetric Archdeacon embeddings* (`arXiv:2212.08491`, main.tex).

### 1. Missing non-degeneracy hypotheses `1 < m` and `1 < n` in Section 3

- **Compiled locations (`arXiv:2212.08491`, `main.tex`)**:
  - Theorem `B1` / `lem:glob_simple` (lines 233–235)
  - Theorem `thm:pos_cyclic` (lines 243–247)
  - Unlabelled Proposition (`Aut₀⁺(Π_{m,n}) ≅ Z_{mn}`, lines 250–253)
  - Theorem `thm:pos_cyclic2` (lines 336–340)
- **Note**:
  Each of these four results assumes only that $q = 2mn + 1$ is a prime power and that $m, n$ are odd and coprime integers, omitting the non-degeneracy conditions $m > 1$ and $n > 1$ (equivalently $m, n \ge 3$). When $m = 1$ and $n = 3$, both $1$ and $3$ are odd and $\gcd(1, 3) = 1$, and $q = 2 \cdot 1 \cdot 3 + 1 = 7$ is prime. However:
  1. The unique element $\epsilon \in \mathbb{F}_7^*$ of multiplicative order $1$ is $\epsilon = 1$, so the $1 \times 3$ Buratti matrix $A_{1,3}$ has single-element columns $[1], [\xi], [\xi^2]$ with nonzero column sums in $\mathbb{Z}_7$. Hence $A_{1,3}$ is a quasi-Heffter array $\mathrm{QH}(1, 3; 3, 1)$, not a Heffter array $\mathrm{H}(1, 3)$.
  2. Although the natural orderings remain compatible on $A_{1,3}$ and define an Archdeacon rotation $\rho_7$ of $K_7$, no edge can lie on a face whose boundary is a simple $1$-cycle (every cycle in a simple graph has length at least $3$; in fact the column-stepped faces of $\rho_7$ have length $7$).
  3. Moreover, the proof of the unlabelled Proposition (line 295) uses $m \neq n$, which fails when $m = n = 1$ even though $\gcd(1, 1) = 1$; for odd coprime integers, $1 < m$ and $1 < n$ are precisely what forces $m \neq n$.
- **Counterexample (`Witness31.lean`)**:
  - `Papers.arxiv_2212_08491.erratum_zmod7_counterexample` proves that over $\mathbb{Z}_7$, `Odd 1`, `Odd 3`, `Nat.Coprime 1 3`, and `Fintype.card (ZMod 7) = 2 * 1 * 3 + 1` all hold, yet for every $\epsilon, \xi \in (\mathbb{Z}_7)^\times$ of orders $1$ and $3$, `colEntrySum (burattiArray 1 3 ε ξ) 0 ≠ 0`, `¬ IsSquareHeffterArray (burattiArray 1 3 ε ξ)`, `¬ HasBiembeddingFaceDegrees (⊤ : SimpleGraph (ZMod 7)) witnessRot7 3 1`, and `(faceBoundaryWalk (⊤ : SimpleGraph (ZMod 7)) witnessRot7 _ d).length ≠ 1` for every dart `d`.
- **Amended statements**:
  - `burattiArray_theorem_B1`, `buratti_pos_cyclic`, `buratti_unlabelled_prop`, and `buratti_pos_cyclic2` in `Papers/arxiv_2212_08491/BurattiSymmetries.lean` (and `HeffterArray.burattiArray_isSquareHeffterArray`, `HeffterArray.burattiArray_isGloballySimple` in `PaperLib/Combinatorics/HeffterArray/BurattiConstruction.lean`) add the explicit hypotheses `1 < m` and `1 < n`.

### 2. Parity condition in the infinite prime family remark (`n = 3`)

- **Compiled location (`arXiv:2212.08491`, `main.tex`, lines 345–350)**:
  - Unnumbered Section 3 Remark on infinitely many classical Heffter primes $p = 2mn + 1$ with $m, n$ odd and coprime.
- **Note**:
  Line 349 states that fixing $n = 3$ and looking for primes $p = 6m + 1$ with $m$ coprime to $3$ ($m \equiv 1, 2 \pmod{3}$) "is equivalent to look for $p \equiv 7, 13 \pmod{18}$." While every prime $p = 6m + 1$ with $m$ odd and coprime to $3$ satisfies $p \equiv 7, 13 \pmod{18}$, the converse fails because the congruence $p \equiv 7, 13 \pmod{18}$ omits the requirement that $m$ be odd. For instance, $p = 13$ is prime and satisfies $13 \equiv 13 \pmod{18}$ with $13 = 6 \cdot 2 + 1$ and $\gcd(2, 3) = 1$, yet $m = 2$ is even (and similarly $p = 61 \equiv 7 \pmod{18}$ yields $m = 10$ even). Requiring $m$ to be both odd and coprime to $3$ corresponds instead to $p \equiv 7, 31 \pmod{36}$, which still comprises two coprime arithmetic progressions modulo $36$ and hence contains infinitely many primes by Dirichlet's theorem.
- **Counterexample (`Witness31.lean`)**:
  - `Papers.arxiv_2212_08491.erratum_prime13_even_m` proves `Nat.Prime 13`, `13 ≡ 13 [MOD 18]`, and `∀ m : ℕ, 13 = 2 * m * 3 + 1 → ¬ Odd m`.
- **Amended statements**:
  - `exists_prime_gt_buratti_7`, `exists_prime_gt_buratti_13`, and `exists_classical_heffter_buratti_prime` in `Papers/arxiv_2212_08491/BurattiSymmetries.lean` select primes via `p ≡ 7 [MOD 36]` and `p ≡ 31 [MOD 36]` (with `p > 7` so `1 < m`), proving both `Odd m` and `Nat.Coprime m 3` alongside `p ≡ 7 [MOD 18]` and `p ≡ 13 [MOD 18]`.

## Source & Attribution

- **Title**: *A class of highly symmetric Archdeacon embeddings*
- **Author(s)**: Simone Costa, Lorenzo Mella
- **Copyright**: Copyright © 2022 Simone Costa, Lorenzo Mella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.08491 (`arXiv:2212.08491v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All mathematical definitions, constructions, lemmas, propositions, theorems, remarks, and the concrete `ZMod 31` example in Sections 1–3 of `main.tex` are proved under standard Lean axioms.
- Combinatorial graph rotation systems (`SimpleGraph.IsGraphRotation`) model cellular embeddings of complete graphs into orientable surfaces as noted in Section 2 (`DefEmbeddings`).
- Section 3's general results (`B1`/`lem:glob_simple`, `thm:pos_cyclic`, the unlabelled Proposition on `Aut₀⁺(Π_{m,n})`, and `thm:pos_cyclic2`) include the non-degeneracy assumptions `1 < m` and `1 < n`, and the `n = 3` prime family uses `p ≡ 7, 31 [MOD 36]` (`Odd m` and `Nat.Coprime m 3`); see `## Formalization Notes` for verified counterexamples showing why both hypotheses are necessary.
- Section 3's brief remark referencing `[B]` (`arXiv:2210.16672`) when `m` and `n` are not both odd and coprime is prose commentary on another preprint and is not stated as a theorem in the paper.

## Module Map

- [Papers/arxiv_2212_08491.lean](Papers/arxiv_2212_08491/): root import module re-exporting all formalization modules.
- [EmbeddingAutomorphisms.lean](Papers/arxiv_2212_08491/EmbeddingAutomorphisms.lean): classical Heffter arrays, embedding isomorphisms, `Aut(Π)`, `Aut⁺(Π)`, `Aut₀(Π)`, `Aut₀⁺(Π)`, `Aut₀⁻(Π)`, translation action, `rem:group`, `lem:fixzero`, `lem:only_plus`, and `uppersize`.
- [BurattiSymmetries.lean](Papers/arxiv_2212_08491/BurattiSymmetries.lean): Buratti rank-one arrays (`B1`/`lem:glob_simple`), Dinitz--Mattern compatible orderings (`prop:orderings`), `thm:pos_cyclic`, multiplicative symmetries `Aut₀⁺(Π_{m,n}) ≃* Multiplicative (ZMod (m * n))`, `thm:pos_cyclic2`, and the infinite prime family (`n = 3`).
- [Witness31.lean](Papers/arxiv_2212_08491/Witness31.lean): concrete `(3, 5)` witness over `ZMod 31` (`A_{3,5}`, `30`-cycle `ρ₀`, multiplier `η = 9`, three `10`-cycles, shifted matrix, face map, `|Aut₀| = 15`, `|Aut| = 465`), plus counterexamples over `ZMod 7` (`m = 1, n = 3`) and `p = 13`.

Foundational reusable carriers and proofs live in:

- [Basic.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/HeffterArray/Basic.lean)
- [ArchdeaconEmbedding.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/HeffterArray/ArchdeaconEmbedding.lean)
- [BurattiConstruction.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/HeffterArray/BurattiConstruction.lean)
- [RibbonGenus.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/GridForcing/RibbonGenus.lean)
- [Faces.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/RibbonGraph/RotationMap/Faces.lean)

## Paper-to-Lean Correspondence

| Source Reference | Lean Declaration(s) |
|:--- |:--- |
| Definition `def:H` (`H(m, n; h, k)` over `ZMod (2nk+1)`) | `ClassicalHeffterArray`, `IsClassicalHeffterArray` |
| Quasi-Heffter / Heffter arrays over `G` | `HeffterArray.IsQuasiHeffterArray`, `HeffterArray.IsHeffterArray`, `HeffterArray.IsSquareHeffterArray` |
| Definition `DefEmbeddings`, `Compatible`, `ArchdeaconEmbedding` | `SimpleGraph.IsGraphRotation`, `HeffterArray.IsCompatibleOrdering`, `HeffterArray.archdeaconLocalRot`, `HeffterArray.archdeaconRot` |
| Theorems `HeffterBiemb` & faces `(F1)`, `(F2)` | `heffterBiemb`, `heffterBiemb_simple`, `HeffterArray.archFacePerm_pow_fst_of_mem`, `HeffterArray.archFacePerm_pow_fst_of_notMem` |
| Definition `DefEmbeddingsIs` & groups `Aut`, `Aut⁺`, `Aut₀`, `Aut₀⁺`, `Aut₀⁻`, `τ_g` | `IsPreservingEmbeddingIso`, `IsReversingEmbeddingIso`, `IsEmbeddingIso`, `EmbeddingAut`, `embeddingAutPlus`, `normal_embeddingAutPlus`, `index_embeddingAutPlus_eq_one_or_two`, `embeddingAutZero`, `embeddingAutPlusZero`, `EmbeddingAutMinusZero`, `translationAut`, `translationAut_sharplyTransitive` |
| Remark `rem:group` | `embeddingAutPlusZero_eq_pow_localRot`, `embeddingAutMinusZero_apply_orbit`, `embeddingAutPlusZeroHomZMod`, `embeddingAutZeroHomDihedral` |
| Lemma `lem:fixzero` | `embeddingAutMinusZero_fix_eq_zero` |
| Proposition `lem:only_plus` | `isEmpty_embeddingAutMinusZero` |
| Remark `uppersize` | `embeddingAutPlusZero_even_pow`, `card_embeddingAutPlusZero_le`, `card_embeddingAutZero_eq_and_le` |
| Section 3 rank-one remark & Theorem `B1` / `lem:glob_simple` | `isRankOne_implies_col_multiple`, `burattiArray_theorem_B1`, `exists_burattiArray_theorem_B1` |
| Proposition `prop:orderings` | `HeffterArray.matrixRowPerm`, `HeffterArray.matrixColPerm`, `prop_orderings` |
| Theorem `thm:pos_cyclic` | `burattiRot`, `buratti_pos_cyclic` |
| Section 3 unlabelled Proposition (`Aut₀⁺(Π_{m,n}) ≅ Z_{mn}`) | `burattiMulAut`, `burattiAutPlusZeroMulEquiv`, `buratti_unlabelled_prop` |
| Theorem `thm:pos_cyclic2` | `burattiAutZeroMulEquiv`, `buratti_pos_cyclic2`, `exists_buratti_pos_cyclic2_of_isPrimePow` |
| Section 3 infinite prime family remark | `exists_prime_gt_buratti_7`, `exists_prime_gt_buratti_13`, `classical_buratti_prime_aut`, `exists_classical_heffter_buratti_prime` |
| Section 3 Example (`m = 3, n = 5, q = 31`) | `burattiMatrix_witness31_eq`, `localRotAtZero_witness31_step`, `localRotAtZero_witness31_pow`, `witness31_mul9_cycles`, `witness31_shifted_matrix_eq`, `witness31_face_map`, `witness31_aut_card` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2212_08491'
lake exe axioms --module 'Papers.arxiv_2212_08491'
```
