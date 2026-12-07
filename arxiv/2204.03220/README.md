# Continuous Comodules (`arXiv:2204.03220v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Continuous Comodules* by Nikken Prima Puspita, Indah Emilia Wijayanti, and
Budi Surodjo (`arXiv:2204.03220v1`).

## Source & Attribution

- **Title**: *Continuous Comodules*
- **Authors / Creators**: Nikken Prima Puspita, Indah Emilia Wijayanti, and Budi Surodjo
- **Source e-print**: `arXiv:2204.03220v1` (2022-04-07), https://arxiv.org/abs/2204.03220
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under the
  Creative Commons CC0 1.0 Universal Public Domain Dedication (`CC0 1.0`), as recorded in the arXiv
  distribution metadata.
- **Source License**: Creative Commons CC0 1.0 Universal Public Domain Dedication —
  https://creativecommons.org/publicdomain/zero/1.0/ (full legal text:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Disclaimer of Warranties**: Consistent with Section 4(b) of the CC0 1.0 Universal legal code,
  the source work is provided `"as-is"`, without warranties or conditions of any kind, express or
  implied.
- **Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2204_03220/`, together with this
  `README.md`, constitute an AI-generated formal mathematical adaptation of `arXiv:2204.03220v1`.
- **Non-Endorsement**: Nothing in this formalization implies any endorsement, sponsorship, or
  review by the original authors or by arXiv.

## Scope & Verification Summary

Every mathematical definition, lemma, proposition, remark, theorem, and corollary across Sections
1–4 of `arXiv:2204.03220v1` (`Continuous_Comodules.tex`, lines
1–877) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s, zero external axioms or megatheorems, and zero unproved open-conjecture
assumptions.

Reusable coalgebraic and lattice-theoretic foundations—including right comodule endomorphism
algebras `TauCeti.Comodule.End`, comodule equivalences `TauCeti.Comodule.Equiv`, left comodules
`Coalgebra.LeftComodule`, flat-coalgebra subcomodule lattices and Peirce decompositions, external
direct-sum comodules and Ó Searcóid's parity cleanness theorem for the countable forward shift
`DirectSum.comodShift`, Wisbauer's map `Coalgebra.alphaMap` and cyclic convolution-dual orbits,
essential and closed subcomodules, Zorn closures and Tuganbaev closed enlargements, and the
`(CM₁)–(CM₃)` hierarchy of CS, quasi-continuous, and continuous comodules—are imported from
`PaperLib.Algebra.Coalgebra.Comodule.End`, `PaperLib.Algebra.Coalgebra.Comodule.Essential`,
and `PaperLib.Algebra.Coalgebra.LeftComodule`. All paper-specific definitions, predicates,
theorems, non-degenerate witnesses, and counterexamples reside strictly inside
`namespace Papers.arxiv_2204_03220`.

## Section-to-Module Mapping

| Source Section (`arXiv:2204.03220v1`) | Lean Module | Highlights |
| :--- | :--- | :--- |
| Shared definitions & classes | `Papers/arxiv_2204_03220/Defs.lean` | `IsCleanComodule`, `IsCleanLeftComodule`, `IsCleanCoalgebra`, `IsInvariant`, `restrict`, `IsEssentialMono`, `IsCoHopfian`, `IsEssentiallyCoHopfian`, `IsConvNonsingular`, `HasAlphaStar`, `orbitSubcomodule`, and `CleanPair` |
| Section 1 (*Introduction*, lines 107–135) & Section 2 (*The Necessary and Sufficient Condition of Clean Comodules*, lines 136–287) | `Papers/arxiv_2204_03220/CleanCriteria.lean` | Convolution product and `C*`-scalar action bridges; `convModuleEndSubring` and `ℤ ↪ ℝ` non-descent; `(WithConv (C →ₗ[R] R))ᵐᵒᵖ ≃+* Comodule.End R C C`, `convDualRingEquivLeftComodEnd`, and `isCleanCoalgebra_iff_isCleanLeftComodule`; unit-perturbation and clean decomposition criteria (`isUnit_sub_iff_exists_compl_bijective`, `isCleanElem_iff_exists_compl_bijective`, `isCleanComodule_iff_forall_exists_compl_equiv`) |
| Section 3 (*Essential Subcomodules and Continuous Comodules*, lines 288–418) | `Papers/arxiv_2204_03220/ContinuousComodules.lean` | `{0}`-intersection and induced-comodule characterizations of `IsEssential`, `IsEssentialIn`, `IsClosed`, and `IsClosureOf`; transitivity (`isEssential_iff_of_le`) and non-flat counterexample `exists_not_isEssentialIn_trans`; closures (`exists_isClosureOf`), closed relative complements, and Tuganbaev closed enlargements (`exists_isClosed_enlargements_of_disjoint`) with counterexample `not_forall_disjoint_exists_le_isEssential_sup`; `(CM₁)–(CM₃)` characterizations, summand permanence, and idempotent extension (`exists_isIdempotentElem_extension`) |
| Section 4, Part 1 (*Clean Continuous Comodules*, lines 419–526 & `α*`/`C*`-nonsingular definitions) | `Papers/arxiv_2204_03220/EssentialMonomorphisms.lean` | Explicit parity clean decomposition of `DirectSum.comodShift`; `f`-invariant subcomodules and `restrict`; `IsEssentialMono`, `IsCoHopfian`, `IsEssentiallyCoHopfian`, and `isEssentiallyCoHopfian_of_isContinuousComodule`; `HasAlphaStar`, `orbitSubcomodule`, and `IsConvNonsingular`; essential-monomorphism lifting (`exists_isIdempotentElem_extension_isEssentialMono_sub`) |
| Section 4, Part 2 (*Clean Continuous Comodules*, lines 527–611 & 659–678) | `Papers/arxiv_2204_03220/CleanPairs.lean` | Residual essential left ideal `residualLeftIdeal` (`isEssential_residualLeftIdeal`); Zorn bounds and direct-sum gluing on `CleanPair`; disjoint preimage lemmas (`CleanPair.eq_zero_of_isMax_of_disjoint_of_apply_mem`, `CleanPair.mem_of_isMax_of_disjoint_of_apply_mem`) |
| Section 4, Part 3 (*Clean Continuous Comodules*, lines 613–771) | `Papers/arxiv_2204_03220/CleanContinuousComodules.lean` | Maximal clean-pair characterization (`CleanPair.isMax_iff_subcomodule_eq_top`), global clean extension (`CleanPair.exists_clean_extension`), and prescribed clean decomposition (`exists_clean_decomposition_zero_on_id_on`); main cleanness theorems `isCleanComodule_of_isCompletelyReducible` and `isCleanComodule_of_isContinuousComodule` and field specializations |
| Intended-domain witnesses & counterexamples | `Papers/arxiv_2204_03220/Witnesses.lean` | Non-degenerate continuous non-semisimple witnesses over `ℤ` (`isCleanComodule_rat_int`) and `MonoidAlgebra ℤ Bool` (`isCleanComodule_rat_prod_bool`, `exists_clean_decomposition_rat_prod_bool`), non-simple 2D completely reducible witness (`isCleanComodule_rat_prod_bool_field`), quasi-continuous non-clean counterexample (`isQuasiContinuousComodule_int_not_isCleanComodule`), plus statement-discrepancy counterexamples |

## Formalization Notes

Four minor statement discrepancies in `arXiv:2204.03220v1`—each paired with compiling
counterexamples on genuine coalgebra and comodule carriers satisfying the paper's standing
assumptions and the sharp repaired theorem used by the paper's own proofs—are documented below
(in addition, `Proposition 1`, `Continuous_Comodules.tex:250` prints
$f(A) \subseteq C$ as a minor typographic slip for $f(A) \subseteq X$ as written on line 284;
`Remark 1`, line 531 prints $e \in \mathrm{End}^C(M)$ for $e \in
\mathrm{End}^C(W)$ as used on lines 560, 604, and 634; and the informal introduction overview on
line 134 parenthetically mentions quasi-continuous comodules, whereas Theorem 1 applies to
continuous left $C^*$-nonsingular comodules—as witnessed by
`Papers.arxiv_2204_03220.isQuasiContinuousComodule_int_not_isCleanComodule`, `ℤ` over `ℤ` is
quasi-continuous and left `ℤ*`-nonsingular yet not clean):

1. **Reversed inclusions in Lemma 3(3) (`Continuous_Comodules.tex:311`
   and line 341 of its proof, `arXiv:2204.03220v1`)**:
   Line 311 states *"If $N_1$ and $N_2$ are two subcomodules of $M$ such that $M_1 \subseteq N_1$,
   $M_2 \subseteq N_2$, $M_1 \cap M_2 = 0$, then $M$ is an essential extension of $M_1 \oplus M_2$,
   and $M_1 \cap K \neq 0$ for every subcomodule $K$ of $M$ that properly contains $M_2$."* Here
   $M_1$ and $M_2$ appear unquantified with reversed inclusions $M_1 \subseteq N_1$ and
   $M_2 \subseteq N_2$, and the disjointness hypothesis $N_1 \cap N_2 = \{0\}$ is omitted. Both
   the proof (lines 339–344, taking $M_2$ to be a closed complement of $N_1$ containing $N_2$ via
   part (2) and $M_1$ to be a closure of $N_1$ via part (1), concluding $N_1 \oplus M_2 \subseteq
   M_1 \oplus M_2 \subseteq M$) and Lemma 4 (`Continuous_Comodules.tex:369`: *"there exist closed
   subcomodules $Q_1, Q_2 \subseteq M$ such that $N_1 \subseteq Q_1$ and $N_2 \subseteq Q_2,
   Q_1 \cap Q_2 = \{0\}$ and $Q_1 \oplus Q_2 \subseteq^e M$"*) follow Remark 19.4(3) of
   A. Tuganbaev, *Rings Close to Regular* (2002), enlarging disjoint subcomodules $N_1, N_2$ to
   disjoint closed subcomodules $M_1 \supseteq N_1$ and $M_2 \supseteq N_2$ with
   $M_1 \oplus M_2 \subseteq^e M$.
   - **Counterexample**: `Papers.arxiv_2204_03220.not_forall_disjoint_exists_le_isEssential_sup`
     (in `Papers/arxiv_2204_03220/ContinuousComodules.lean`) shows that in
     $M = \bigoplus_{i \in \mathrm{Fin}\,3} \mathbb{Z}$ over the flat $\mathbb{Z}$-coalgebra
     $C = \mathbb{Z}$, the first two coordinate summands $N_1, N_2$ are nonzero and disjoint, yet
     no subcomodules $M_1 \subseteq N_1$ and $M_2 \subseteq N_2$ make $M_1 \oplus M_2$ essential
     because the third coordinate summand misses $N_1 \oplus N_2$.
   - **Repaired theorem**: `Papers.arxiv_2204_03220.exists_isClosed_enlargements_of_disjoint`
     (in `Papers/arxiv_2204_03220/ContinuousComodules.lean`, specializing
     `TauCeti.Subcomodule.exists_isClosed_pair_of_disjoint` in
     `PaperLib/Algebra/Coalgebra/Comodule/Essential.lean`), used downstream in Lemma 4
     (`Papers.arxiv_2204_03220.exists_isIdempotentElem_extension`).

2. **Omission of `"essential"` in the $C^*$-annihilator hypothesis of Theorem 1
   (`Continuous_Comodules.tex:614` and line 679 of its proof, `arXiv:2204.03220v1`)**:
   Line 614 states *"Let $C$-comodule $M$ be either a semisimple $C$-comodule or a continuous
   comodule. No nonzero element of $M$ is annihilated by a left ideal of $C^*$."* Literally, the
   zero ideal $\{0\} \subseteq C^*$ annihilates every element of $M$, restricting the statement to
   $M = \{0\}$; even restricting to *nonzero* left ideals fails whenever $C^*$ has nontrivial
   idempotents. As written in the proof (lines 650 and 655–656) and in the concluding summary
   (lines 765–770, matching Theorem 3.7 of V. P. Camillo, D. Khurana, T. Y. Lam, W. K. Nicholson,
   and Y. Zhou, *Continuous Modules are Clean*, *J. Algebra* **304**, 2006, 94–111), no
   $C^*$-annihilator assumption is needed in the semisimple branch, and in the continuous branch
   the intended hypothesis is left $C^*$-nonsingularity
   (`Papers.arxiv_2204_03220.IsConvNonsingular`): no nonzero element of $M$ is annihilated by
   an **essential** left ideal of $C^*$—indeed, for $W \subseteq^e E$ and $y \in E$, the residual
   left ideal $I = \{\alpha \in C^* \mid \alpha \rightharpoonup y \in W\}$ on line 661 is always
   essential in $C^*$ under `HasAlphaStar` (`Papers.arxiv_2204_03220.residualLeftIdeal`,
   `Papers.arxiv_2204_03220.isEssential_residualLeftIdeal`). (On line 767, *"an essential left
   ideal $C^* m$ of the dual algebra $C^*$"* also contains a stray symbol $C^* m$.)
   - **Counterexamples** (`Papers/arxiv_2204_03220/Witnesses.lean`):
     `Papers.arxiv_2204_03220.exists_leftIdeal_annihilator_rat_int` (zero ideal $\perp \subseteq
     \mathbb{Z}^*$ annihilating $1 \neq 0$ on $M = \mathbb{Q}$) and
     `Papers.arxiv_2204_03220.exists_nonzero_leftIdeal_annihilator_rat_prod_bool` (nonzero
     non-essential principal left ideal $C^* \cdot \delta_{\mathrm{true}}$ annihilating $(1, 0)$
     on the continuous, left $C^*$-nonsingular, clean comodule $M = \mathbb{Q} \times \mathbb{Q}$
     over $C = \mathrm{MonoidAlgebra}\;\mathbb{Z}\;\mathrm{Bool}$).
   - **Repaired theorems**: `Papers.arxiv_2204_03220.CleanPair.isMax_iff_subcomodule_eq_top`,
     `Papers.arxiv_2204_03220.CleanPair.exists_clean_extension`,
     `Papers.arxiv_2204_03220.isCleanComodule_of_isCompletelyReducible`,
     `Papers.arxiv_2204_03220.isCleanComodule_of_isContinuousComodule`, and
     `Papers.arxiv_2204_03220.isCleanComodule_of_isCompletelyReducible_or_isContinuousComodule`
     (in `Papers/arxiv_2204_03220/CleanContinuousComodules.lean`).

3. **Unit vs. idempotent restriction clause in Theorem 1(C)
   (`Continuous_Comodules.tex:620–621` and lines 631 and 637–645 of its proof,
   `arXiv:2204.03220v1`)**:
   Lines 620–621 state *"Then there exists a clean decomposition $f = u + e$ where $e$ is an
   idempotent element of $\mathrm{End}^C(M)$ and $u$ is a unit of $\mathrm{End}^C(M)$ restricted
   to zero on $W_1$ and to identity on $W_2$."* A unit $u$ is injective and cannot vanish on a
   nonzero $W_1$, nor can $u|_{W_2} = \mathrm{id}_{W_2}$ hold when $W_2 = M \neq \{0\}$ and
   $f = 0$ (unless $2 \cdot \mathrm{id}_M = 0$). As shown in the proof (lines 627–634,
   constructing $e_0 : W_1 \oplus W_2 \to W_2$, $w_1 + w_2 \mapsto w_2$, and line 640 computing
   $u|_{W_0}(w_2) = -(1 - f)_{W_0}(w_2)$) and in Camillo et al. (2006, Theorem 3.7(3)), it is the
   **idempotent $e$** that restricts to $0$ on $W_1$ and to $\mathrm{id}_{W_2}$ on $W_2$, while
   $u = f - e$ restricts to $f|_{W_1}$ on $W_1$ and to $-(1 - f)|_{W_2}$ on $W_2$.
   - **Counterexamples** (`Papers/arxiv_2204_03220/Witnesses.lean`): on $(\mathbb{Q}, \mathbb{Q},
     \mathbb{Q})$, `Papers.arxiv_2204_03220.not_exists_clean_isUnit_zero_on_first_rat` ($f = 1$,
     $W_1 = \top$, $W_2 = \perp$) and
     `Papers.arxiv_2204_03220.not_exists_clean_isUnit_id_on_second_rat` ($f = 0$, $W_1 = \perp$,
     $W_2 = \top$).
   - **Repaired theorems**: `Papers.arxiv_2204_03220.exists_clean_decomposition_zero_on_id_on`,
     `Papers.arxiv_2204_03220.exists_clean_decomposition_zero_on_id_on_of_equiv`, and
     `Papers.arxiv_2204_03220.exists_clean_decomposition_zero_on_id_on_of_bijOn`
     (in `Papers/arxiv_2204_03220/CleanContinuousComodules.lean`), together with the non-trivial
     positive witness `Papers.arxiv_2204_03220.exists_clean_decomposition_rat_prod_bool` in
     `Papers/arxiv_2204_03220/Witnesses.lean`.

4. **Omission of the standing $R$-flatness hypothesis on $C$ in Section 3 (Lemma 2 and Lemma 3,
   `Continuous_Comodules.tex:297–313` and lines 314–346, `arXiv:2204.03220v1`)**:
   Whereas Sections 1–2, Lemma 4 (`Continuous_Comodules.tex:362`), and Section 4 explicitly assume
   that $C$ is a flat $R$-module, Lemma 2 (`Continuous_Comodules.tex:297–299`, which also prints
   *"$R$-coalgebra $R$"* for *"$R$-coalgebra $C$"*) and Lemma 3 (`Continuous_Comodules.tex:307–313`)
   omit flatness, even though their proofs form binary subcomodule intersections ($K \cap L$,
   $L \cap N$, $G \cap K$, $M_1 \cap M_2$) and use induced subcomodule coactions. While the
   forward implication of Lemma 2 (`Papers.arxiv_2204_03220.isEssentialIn_and_isEssential_of_isEssential`)
   holds without flatness, the converse implication of Lemma 2 and all three parts of Lemma 3
   require `[Module.Flat R C]`.
   - **Counterexample**: `Papers.arxiv_2204_03220.exists_not_isEssentialIn_trans` (in
     `Papers/arxiv_2204_03220/ContinuousComodules.lean`) constructs a non-flat $\mathbb{Z}$-coalgebra
     $C = \mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})^2$ and right $C$-comodule
     $M = (\mathbb{Z}/2\mathbb{Z})^2 \times \mathbb{Z}/8\mathbb{Z}$ with subcomodules
     $K \subseteq^e N \subseteq^e P$ such that $K \not\subseteq^e P$ (refuting relative-essentiality
     transitivity and the converse step of Lemma 2 without flatness), and such that $N$ is maximal
     among subcomodules in which $K$ is essential yet $N$ is not closed (refuting the
     Zorn-maximality closure step in the proof of Lemma 3(1) at `Continuous_Comodules.tex:320`
     without flatness).
   - **Repaired theorems**: `Papers.arxiv_2204_03220.isEssential_iff_of_le`,
     `Papers.arxiv_2204_03220.isEssential_iff_isEssential_comap_subtype_of_le`,
     `Papers.arxiv_2204_03220.exists_isClosureOf`,
     `Papers.arxiv_2204_03220.exists_isClosed_complement_of_disjoint`, and
     `Papers.arxiv_2204_03220.exists_isClosed_enlargements_of_disjoint` (in
     `Papers/arxiv_2204_03220/ContinuousComodules.lean`), each making `[Module.Flat R C]` explicit.
