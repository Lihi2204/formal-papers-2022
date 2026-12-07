# Generalization of the Basis Theorem for the $B$-Type Coxeter Groups (`arXiv:2205.00596v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sawsan Khaskeia and Robert Shwartz, *"Generalization of the basis theorem
for the $B$-type Coxeter groups"*, `arXiv:2205.00596v1` (`arXiv:2205.00596`).

## Formalization Notes

The notes below record three typographical discrepancies in the compiled statements of Sawsan
Khaskeia and Robert Shwartz, *"Generalization of the basis theorem for the $B$-type Coxeter
groups"*, `arXiv:2205.00596v1` (`main.tex`), together with the
corresponding counterexamples on canonical Coxeter carriers and the sharp amended statements
proved in Lean 4 under standard Lean axioms.

### 1. Inner Product Upper Limit in Lemma 3.0.4 (, `main.tex:768–772`)

- **Compiled statement (`main.tex:771`)**: States that for $1 \le i \le k_1$,
  $\tau_{k_1}^{-i} \cdot \tau_{k_2}^i$ equals the element
  $\prod_{j_1 = k_1}^{k_2 - 1} \prod_{j_2 = 0}^{j_1 + i - 1} s_{j_1 - j_2}$ of $\dot{S}_n$.
- **Note**: With upper limit $j_1 + i - 1$, when $j_2 = j_1$ the factor $s_0$ appears
  (which lies outside $\dot{S}_n$), and when $j_2 > j_1$ the subscript $j_1 - j_2$ becomes
  negative. At $n = 3$, $k_1 = 2$, $k_2 = 3$, $i = 1$, the single outer index $j_1 = 2$ gives
  $j_1 + i - 1 = 2$ and the word $s_2 \cdot s_1 \cdot s_0 \notin \dot{S}_3$, whereas
  $\tau_2^{-1} \cdot \tau_3 = s_2$. As confirmed by the author's own proof (`main.tex:789, 794,
  826`), each descending block has $i$ generators $s_{j_1} \cdot s_{j_1 - 1} \cdots s_{j_1 - (i - 1)}$,
  so the inner upper limit is $i - 1$.
- **Counterexample and formalization**:
  - Disproof of literal upper limit on `SignedPerm 3`:
    `Papers.arxiv_2205_00596.bnGenTau_zpow_neg_mul_unrepaired_counterexample`
    (`Papers/arxiv_2205_00596/ParabolicOGS.lean`).
  - Repaired decomposition and membership in $\dot{S}_n$:
    `Papers.arxiv_2205_00596.bnGenTau_zpow_neg_mul_bnGenTau_zpow` and
    `Papers.arxiv_2205_00596.bnGenTau_zpow_neg_mul_bnGenTau_zpow_mem_bnParabolicS`
    (`Papers/arxiv_2205_00596/ParabolicOGS.lean`).

### 2. Odd-Integer Summand Sign in Lemma 5.0.1 (, `main.tex:1487–1489`)

- **Compiled statement (`main.tex:1488`)**: Writes
  $\ell(\tau_k^{-k}) = \sum_{i=0}^{k-1} (2i - 1) = k^2$ for $1 \le k \le n$.
- **Note**: Indexing from $i = 0$ to $k - 1$, the summand $2i - 1$ evaluates at $n = 1$,
  $k = 1$ to $2 \cdot 0 - 1 = -1 \ne 1 = 1^2 = \ell(\tau_1^{-1})$ (and in general
  $\sum_{i=0}^{k-1} (2i - 1) = k^2 - 2k$). In the proof (`main.tex:1493`), the $i$-th normal-form
  block $\prod_{j=0}^{2i} s_{|i - j|}$ has $2i + 1$ simple reflections, yielding
  $\sum_{i=0}^{k-1} (2i + 1) = k^2$.
- **Counterexample and formalization**:
  - Disproof of $\sum_{i=0}^{k-1} (2i - 1) = k^2$ at $n = 1, k = 1$:
    `Papers.arxiv_2205_00596.sum_two_mul_sub_one_counterexample`
    (`Papers/arxiv_2205_00596/AlternatingFactorization.lean`).
  - Repaired Coxeter length identities $\ell(\tau_k^{-k}) = \sum_{i=0}^{k-1} (2i + 1) = k^2$:
    `Papers.arxiv_2205_00596.length_bnGenTau_zpow_neg_self`
    (`Papers/arxiv_2205_00596/AlternatingFactorization.lean`).

### 3. Repeated $v_{r-1}$ Term in Alternating Coxeter Length Display (`main.tex:1548–1551`)

- **Compiled statement (`main.tex:1550`)**: For $\pi = u_1 \cdot v_1 \cdot u_2 \cdot v_2 \cdots u_r$
  in the unique presentation of Theorem 4.0.1, the informal ellipsis display reads
  $\ell(\pi) = \ell(u_r) + \ell(v_{r-1}) - \ell(u_{r-1}) - \ell(v_{r-1}) + \ell(u_{r-2}) + \ell(v_{r-2}) - \cdots + (-1)^{r-1} \ell(u_1)$,
  repeating $\ell(v_{r-1})$ with opposite signs instead of $-\ell(v_{r-2})$.
- **Note**: At $n = 3$, $r = 3$ with $u_1 = u_2 = u_3 = 1$, $v_1 = \tau_1^1$, and
  $v_2 = \tau_2^2$ ($\pi = \tau_1^1 \cdot \tau_2^2$), $\ell(\pi) = 3$, whereas
  $\ell(u_3) + \ell(v_2) - \ell(u_2) - \ell(v_2) + \ell(u_1) = 0$. The closed-form summation proved
  in the body of the proof (`main.tex:1574, 1601, 1605`) and illustrated in Example 5.0.4
  (`main.tex:1624`) is
  $\ell(\pi) = \ell(u_r) + \sum_{i=1}^{r-1} (-1)^{r - 1 - i} (\ell(v_i) - \ell(u_i))$.
- **Counterexample and formalization**:
  - Disproof of the cancelling $v_{r-1}$ expression at $n = 3, r = 3$:
    `Papers.arxiv_2205_00596.coxeterLength_repeated_v_counterexample`
    (`Papers/arxiv_2205_00596/AlternatingFactorization.lean`).
  - Repaired alternating Coxeter length formula:
    `Papers.arxiv_2205_00596.coxeterLength_of_isBnAltFactorization` and
    `Papers.arxiv_2205_00596.coxeterLength_bnAltFactorization`
    (`Papers/arxiv_2205_00596/AlternatingFactorization.lean`).

## Source & Attribution

- **Title**: *Generalization of the basis theorem for the B-type Coxeter groups*
- **Author(s)**: Sawsan Khaskeia, Robert Shwartz
- **Copyright**: Copyright © 2022 Sawsan Khaskeia, Robert Shwartz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00596 (`arXiv:2205.00596v1`, `arXiv:2205.00596`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, propositions, lemmas, theorems, and worked examples across Sections 1–6 of
`arXiv:2205.00596v1` are formalized inside `namespace Papers.arxiv_2205_00596` and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems
or conditional conjecture hypotheses. Three typographical discrepancies in the compiled source text
are documented with counterexamples and adjusted formulations in `## Formalization Notes`.

### Canonical Mathematical Carriers

- **Symmetric group $S_n$**: `Equiv.Perm (Fin n)` equipped with `TauCeti.permCoxeterSystem n : CoxeterSystem (CoxeterMatrix.A (n - 1)) (Equiv.Perm (Fin n))`, descent sets (`Equiv.Perm.descentSet`), and major index (`Equiv.Perm.majorIndex`).
- **Hyperoctahedral Coxeter group $B_n$**: `SignedPerm n` equipped with its reversed-index Type-$B_n$ Coxeter system `SignedPerm.coxeterSystemRev n : CoxeterSystem ((CoxeterMatrix.B n).reindex Fin.revPerm) (SignedPerm n)` and longest element `SignedPerm.longestElement` (`PaperLib/Combinatorics/SignedPermutation/Coxeter.lean`), unsigned permutation embedding `SignedPerm.permEmbedHom` ($\dot{S}_n \hookrightarrow B_n$, `PaperLib/Combinatorics/SignedPermutation/TypeD.lean`), and parabolic embeddings `SignedPerm.castLEEmb` ($\dot{B}_k \hookrightarrow B_n$), prefix sign-reversals `SignedPerm.prefixNeg`, and Björner–Brenti normal reduced words `SignedPerm.normalWordEquiv` (`PaperLib/Combinatorics/SignedPermutation/NormalForm.lean`).
- **Left-to-right one-line convention**: Under standard group multiplication `*`, the paper's left-to-right one-line evaluation $(\pi_1 \cdot \pi_2)(j) = \pi_2(\pi_1(j))$ corresponds to `symOneLine π j = π⁻¹ j` on `Equiv.Perm (Fin n)` and `bnOneLine π j = π⁻¹.signedVal j` on `SignedPerm n`, preserving all Coxeter word products, left descents $s_i \cdot \pi$, and ordered generating system products verbatim.

## Module Map

- [`Papers/arxiv_2205_00596.lean`](Papers/arxiv_2205_00596/) — Umbrella module re-exporting all formalization modules.
- [`SymmetricOGS.lean`](Papers/arxiv_2205_00596/SymmetricOGS.lean) — Section 1: universe-polymorphic `OrderedGeneratingSystem` of a group, symmetric group Coxeter conventions, normal reduced words (`symNormEquiv`), canonical cycles $t_m = \prod_{j=1}^{m-1} s_j$, standard OGS of $S_n$ (`symStandardOGS`), and three-case exchange laws (`symGenT_exchange`).
- [`SymmetricElementary.lean`](Papers/arxiv_2205_00596/SymmetricElementary.lean) — Section 1: sparse standard OGS canonical presentations (`symCanonicalWord`), standard OGS elementary elements (`IsSymOGSElementary`), Coxeter length formula $\ell(\pi) = \sum k_j i_{k_j} - \mathrm{maj}(\pi)^2$, subword strict subadditivity, and singleton descent set $\mathrm{des}(\pi) = \{\mathrm{maj}(\pi)\}$.
- [`SymmetricFactorization.lean`](Papers/arxiv_2205_00596/SymmetricFactorization.lean) — Section 1: standard OGS elementary factorizations (`IsSymOGSElementaryFactorization`, `symElemFactorCount`), existence and uniqueness (`existsUnique_symOGSElementaryFactorization`), boundary generator sharing, descent decomposition, and closed-form Coxeter length identities.
- [`HyperoctahedralOGS.lean`](Papers/arxiv_2205_00596/HyperoctahedralOGS.lean) — Section 2 (, , , , , and Proposition 2.1.8): signed one-line action (`bnOneLine`, `bnEval`), left descent set (`bnDes`), normal reduced words (`existsUnique_bnNormalForm`), canonical generators $\tau_k = \prod_{j=0}^{k-1} s_j = s_0 \cdot t_k$ (`bnGenTau`), explicit power formulas, generalized standard OGS on $[-k, k)$ (`existsUnique_bnOGS`, `bnOGSEquiv`, `bnStandardOGS`), and eight-subcase exchange laws (`bnGenTau_exchange`).
- [`ParabolicOGS.lean`](Papers/arxiv_2205_00596/ParabolicOGS.lean) — Section 3, Part 1: parabolic subgroup $\dot{S}_n$ (`bnParabolicS`, `bnParabolicSEquiv`), balanced $\tau$-power ratios, characterization of generalized standard OGS presentations of $\dot{S}_n$ (`mem_bnParabolicS_iff_bnCanonicalWord`), and conversion to the standard OGS of $S_n$.
- [`ParabolicFactorization.lean`](Papers/arxiv_2205_00596/ParabolicFactorization.lean) — Section 3, Part 2: characterization of standard OGS elementary elements in $\dot{S}_n$ (`isSymOGSElementary_iff_bnCanonicalWord`) and equality between the minimal elementary factor count $z(\pi)$ and the number of negative generalized OGS exponents (`symElemFactorCount_eq_card_neg_bnOGSExp`).
- [`AlternatingFactorization.lean`](Papers/arxiv_2205_00596/AlternatingFactorization.lean) — Sections 4–5 (, , , and Theorem 5.0.3): unique alternating factorization $u_1 \cdot v_1 \cdot u_2 \cdot v_2 \cdots u_r$ on $B_n$ (`BnAltFactorization`, `existsUnique_bnAltFactorization`), Coxeter length $\ell(\tau_k^{-k}) = k^2$, weighted Coxeter length $\ell(\pi) = \sum k_j i_{k_j}$ on $\dot{S}_n$, and alternating Coxeter length formula on $B_n$ (`coxeterLength_of_isBnAltFactorization`).
- [`DescentCharacterization.lean`](Papers/arxiv_2205_00596/DescentCharacterization.lean) — Section 6 (, Proposition 6.0.3, Theorem 6.0.4, Theorem 6.0.5): left descent characterizations for $\pi \in \dot{S}_n$ ($s_k \in \mathrm{des}(\pi) \iff i_k < 0$), $\mathrm{des}(\tau_k^{-k}) = \{0, \dots, k - 1\}$, $\mathrm{des}(v \cdot u)$, and $\mathrm{des}(u \cdot v)$.
