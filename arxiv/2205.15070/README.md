# Krasner $(m,n)$-hyperring of fractions (`arXiv:2205.15070`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of M. Anbarloei, *"Krasner $(m,n)$-hyperring of fractions"*
(`arXiv:2205.15070v1`, source dated 2022-05-30 in `SOURCE_LICENSE.txt`),
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero extra axioms.

## Formalization Notes

The notes below record three mathematical discrepancies identified in the compiled LaTeX source of
M. Anbarloei, *"Krasner $(m,n)$-hyperring of fractions"* (`arXiv:2205.15070`, dated 2022-05-30 in
`SOURCE_LICENSE.txt`; all line numbers refer to
`main.tex` prior to `\end{document}` at line 1101). Each discrepancy
is accompanied by a compiling counterexample in `Papers/arxiv_2205_15070/Examples.lean` and the
corresponding amended statement in the formalization.

### 1. Example 4.6 (`main.tex:865-873`): Printed multiplication value $g(1, 2, 2) = 2$ violates distributivity

- **Printed statement (`main.tex:865-870`)**: On $R = \{0, 1, 2\}$, the $3$-ary hyperoperation $f$
  is given by the ternary sign hypergroup table (with $2$ playing the role of $-1$), and the
  $3$-ary multiplication $g$ is specified as
  $$g(1, 1, 1) = 1, \quad g(1, 1, 2) = g(1, 2, 2) = g(2, 2, 2) = 2, \quad g(0, x_1, x_2) = 0.$$
- **Note**: With $g(1, 2, 2) = 2$, the operation $g$ fails to distribute over $f$. Taking
  slot $i = 1$, $a = (2, 0, 1)$, and $x = (1, 2, 0)$, we have $f(1, 2, 0) = \{0, 1, 2\}$, so
  $$0 = g(2, 0, 1) \in g(2, f(1, 2, 0), 1),$$
  whereas
  $$f(g(2, 1, 1), g(2, 2, 1), g(2, 0, 1)) = f(2, 2, 0) = \{2\},$$
  which does not contain $0$. Equivalently, in a Krasner hyperring one must have
  $g(2, -1, 1) = -g(2, 1, 1) = -2 = 1$, contradicting $g(2, 2, 1) = 2$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2205_15070.example_printed_table_not_distributive` in
  `Papers/arxiv_2205_15070/Examples.lean` proves `¬ NAryHyperop.IsDistributive printedHyperF printedOpG`.
- **Formalization**: Setting $g(1, 2, 2) = 1$ (matching $(-1) \cdot (-1) \cdot 1 = 1$ in the sign
  hyperfield) yields a genuine commutative unital Krasner $(3, 3)$-hyperring `TernarySign`
  (`CommKrasnerNAryHyperring TernarySign 3 3`), in which $S = \{1, 2\}$ is a $3$-ary multiplicative
  subset, $P = \{0\}$ is a $3$-ary prime hyperideal, and $S^{-1}P = \{0/1\}$ is a $3$-ary prime
  hyperideal of $S^{-1}R$ (`ternarySign_localizePrime`, `ternarySign_localizePrime_eq_singleton`).

### 2. Lemma 4.3 (`main.tex:823-825`): Missing properness hypothesis $M \neq R$

- **Printed statement (`main.tex:823-825`)**: "Let $R$ be a Krasner $(m,n)$-hyperring such that
  $M$ is a hyperideal of $R$. If each $x \in R - M$ is invertible, then $M$ is a maximal hyperideal
  of $R$."
- **Note**: In the paper's subsequent Theorem 4.4 (`main.tex:829-857`), a maximal hyperideal
  is required to be proper ($M \neq R$, proved explicitly at line 855 before invoking the
  complement-invertibility criterion). Without the hypothesis $M \neq R$, taking $M = R$ makes
  $R \setminus M = \varnothing$, so the hypothesis holds vacuously while $M = R$ is not a maximal
  hyperideal.
- **Compiling counterexample**: `Papers.arxiv_2205_15070.erratum_lemma_823_counterexample` in
  `Papers/arxiv_2205_15070/Examples.lean` verifies on the multivalued Krasner $(3, 3)$-hyperring
  `TernarySign` that `M = ⊤` satisfies `∀ x ∉ M, IsInvertible x` while `¬ M.IsMaximal`.
- **Formalization**: `Papers.arxiv_2205_15070.lemma_maximal_of_compl_invertible` in
  `Papers/arxiv_2205_15070/Hyperideals.lean` adds the properness hypothesis `hM : M ≠ ⊤` and proves
  `M.IsMaximal` (together with `le_of_ne_top_of_compl_invertible`, establishing that every proper
  hyperideal is contained in `M`).

### 3. Section 3 definition of $\sim$ (`main.tex:225-229`): Omitted minus sign in the printed formula

- **Printed statement (`main.tex:225-229`)**: The equivalence relation on $R \times S$ is printed as
  $(r, s) \sim (r', s')$ iff there exists $s \in S$ (shadowing the denominator $s$) such that
  $$0 \in g(s, f(g(r, s', 1^{(n-2)}), g(r', s, 1^{(n-2)}), 0^{(m-2)}), 1^{(n-2)}),$$
  omitting the minus sign before $g(r', s, 1^{(n-2)})$. From line 237 onward in the proof of
  Theorem 3.1 and throughout the rest of the paper, the author uses the intended signed formula
  $$0 \in g(t, f(g(r, s', 1^{(n-2)}), -g(r', s, 1^{(n-2)}), 0^{(m-2)}), 1^{(n-2)}).$$
- **Note**: Without the minus sign, the relation fails to be reflexive in general (for
  example, on $\mathbb{Z}$ with $S = \{1\}$, $(1, 1)$ is not related to $(1, 1)$ since
  $1 \cdot 1 + 1 \cdot 1 = 2 \neq 0$).
- **Compiling counterexample**: `Papers.arxiv_2205_15070.erratum_fracRel_without_neg_not_refl` in
  `Papers/arxiv_2205_15070/Examples.lean` disproves reflexivity (and hence `Equivalence`) of
  `printedFracRelWithoutNeg` on `DiscreteHyper ℤ` (with $m = n = 2$, $S = \{1\}$).
- **Formalization**: `Papers.arxiv_2205_15070.fracRel` in `Papers/arxiv_2205_15070/Localization.lean`
  uses the intended signed formula from `main.tex:237` and proves `Equivalence (fracRel S)` in
  `fracRel_equivalence`.

### Scope Clarifications (Not Formalization notes)

- **Arity generality ($m, n \ge 2$)**: Several Section 3 expressions in `main.tex` (e.g., lines 280
  and 461) write $1^{(n-m)}$, implicitly assuming $m \le n$. Defining the localization hyperaddition
  via finite products in `BinarySlice R m n` works uniformly for all $m, n \ge 2$, and
  `haddN_mkFrac_of_le` / `lemma_11_part4_of_le` prove verbatim agreement with the paper's padded
  $n$-ary formulas whenever $m \le n$.
- **Nontriviality in Theorem 3.9 (`main.tex:779-784`)**: Taking $S = R \setminus \{0\}$
  under the paper's standing assumption $1 \in S$ (`main.tex:175`) requires $1 \neq 0$, which is
  recorded explicitly as `[Nontrivial R]` in `Papers.arxiv_2205_15070.theorem_15`.

## Source & Attribution

- **Title**: *Krasner $(m,n)$-hyperring of fractions*
- **Author**: M. Anbarloei
- **Identifier & URL**: `arXiv:2205.15070` (<https://arxiv.org/abs/2205.15070>), dated 2022-05-30
  (per `SOURCE_LICENSE.txt`; no separate `arxiv_metadata.json` is
  present in the staged source directory).
- **Copyright**: Original paper copyright © 2022 the author(s).
- **License**: Licensed under the Creative Commons Attribution 4.0 International License (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>). The original work is provided without
  warranties as specified in the CC BY 4.0 legal code.
- **Modifications / Adaptation Notice**: This Lean 4 formalization is an AI-generated adaptation in
  which mathematical definitions, statements, and proofs from `main.tex`
  are translated and verified in Lean 4, with three source-statement discrepancies repaired and
  documented with compiling counterexamples in `## Formalization Notes`. No endorsement by the
  original author is implied.

## Scope & Summary

- **Foundations (`PaperLib.Algebra.Hyperstructure.NAry.*`)**: Universe-polymorphic,
  paper-independent theory of $n$-ary operations and hyperoperations (`Tuple`, `Operation`),
  canonical $m$-ary hypergroups and commutative unital Krasner $(m, n)$-hyperrings (`Hyperring`),
  equivalence with binary `CommKrasnerHyperring` via binary slices and finite hypersum/product
  reconstruction (`BinaryBridge`, `FromBinary`), invertible elements, strong homomorphisms, $n$-ary
  multiplicative subsets, and hyperintegral domains (`Morphism`), hyperideals, prime/maximal/primary/
  2-absorbing hyperideals, Krull prime existence, and prime radicals (`Hyperideal`), and additive
  hyperideal quotients $R / I$ with Ameri–Norouzi Theorem 4.6 (`Quotient`).
- **Paper Modules (`Papers.arxiv_2205_15070.*`)**: Every compiled definition, lemma, theorem,
  corollary, and example in Sections 3–5 of `main.tex` (up to
  `\end{document}` at line 1101) is formalized strictly inside `namespace Papers.arxiv_2205_15070`:
  - `Localization.lean` — equivalence relation $\sim$ on $R \times S$, fraction hyperring
    `HyperringFrac R m n S`, canonical `CommKrasnerNAryHyperring` structure for all $m, n \ge 2$
    (agreeing verbatim with the paper's printed formula when $m \le n$), Lemma 3.2,
    and the natural homomorphism $\phi : R \to S^{-1}R$ (Theorem 3.4).
  - `UniversalProperty.lean` — properties of $\phi$ (Theorem 3.5), unconditional
    universal property (Theorem 3.6, without assuming $k(0) = 0$ or $k(1) = 1$),
    isomorphism criterion (Corollary 3.7), domain localization (Theorem 3.8),
    and hyperfields of fractions (Theorem 3.9, with explicit `[Nontrivial R]` so
    $1 \in R \setminus \{0\}$).
  - `Hyperideals.lean` — localized hyperideals $S^{-1}I$, Theorem 4.1, extension of
    every hyperideal (Theorem 4.2), repaired maximality lemma (Lemma 4.3 with properness $M \neq \top$),
    unique maximal hyperideal of $R_P$ (Theorem 4.4), localization of prime (Theorem 4.5), primary
    (Theorem 4.8), and $n$-ary 2-absorbing (Theorem 4.9) hyperideals, and radical commutation
    (Lemma 4.7).
  - `QuotientLocalization.lean` — image multiplicative subsets (Lemma 5.1), quotient-localization
    isomorphism $\bar{S}^{-1}(R/I) \cong S^{-1}R / S^{-1}I$ (Theorem 5.2), residue
    hyperfields at primes (Example 5.3), and nested prime localization $(R/Q)_{P/Q} \cong R_P/QR_P$
    (Example 5.4).
  - `Examples.lean` — disproof of the printed multiplication table in Example 4.6 ($g(1, 2, 2) = 2$),
    repaired ternary sign hyperfield ($g(1, 2, 2) = 1$), compiling counterexamples for all three
    items in `## Formalization Notes`, and joint intended-domain non-vacuity checks on the
    multivalued non-ring Krasner $(3, 3)$-hyperring `TernarySign`.
- **Formalization notes**: Three compiled source discrepancies are repaired and backed by compiling
  counterexamples in `## Formalization Notes` and `Examples.lean`: (1) the printed relation at
  `main.tex:226-229` omits the minus sign corrected at `main.tex:237`; (2) Lemma 4.3
  (`main.tex:823-825`) omits properness $M \neq R$; (3) Example 4.6 (`main.tex:865-873`) prints
  $g(1, 2, 2) = 2$, violating distributivity, whereas $g(1, 2, 2) = 1$ yields the ternary sign
  hyperfield satisfying every claimed property.

## Theorem & Definition Correspondence

All source line numbers refer to the compiled body of `main.tex`
(`arXiv:2205.15070`, ending at `\end{document}` on line 1101). Declarations prefixed by
`NAryHyperstructure.` live in `PaperLib.Algebra.Hyperstructure.NAry.*`; all paper declarations
live in `Papers.arxiv_2205_15070.*`.

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Sec 2 Defs (`main.tex:99-159`) | `NAryHyperop.*`, `NAryOp.*`, `CanonicalNAryHypergroup`, `CommKrasnerNAryHyperring` | Matches commutative unital Krasner $(m, n)$-hyperrings for arbitrary $m, n \ge 2$ on universe-polymorphic `Type*`. | Exact Dörnte associativity, commutativity, scalar zero/identity, reversibility, distributivity, and absorbing zero. | Canonical `PaperLib` `NAryHyperstructure` carriers bridging to `CommKrasnerHyperring`. | Jointly inhabited by multivalued non-ring `TernarySign` ($m = n = 3$); all `Fin` indices guarded. | FAITHFUL |
| Sec 2 Hyperideal & Prime (`main.tex:160-170`) | `NAryHyperstructure.Hyperideal`, `Hyperideal.IsPrime`, `Hyperideal.isPrime_iff_elem` | Arbitrary commutative unital Krasner $(m, n)$-hyperring $R$ and hyperideal $I$. | Ideal-level prime definition and Ameri–Norouzi Lemma 4.5 elementwise characterization. | `Hyperideal` (`SetLike`, `CompleteLattice`), `NAryHyperstructure.Hyperideal.IsPrime`. | Verified on `ternarySignP = ⊥` in `TernarySign` ($3$-ary multivalued hyperfield). | FAITHFUL |
| Sec 2 Mult. subset, Domain, Invertible, Hom (`main.tex:171-191`) | `NAryMultSubset`, `IsHyperIntegralDomain`, `IsInvertible`, `NAryHyperringHom`, `NAryHyperringEquiv` | Exact Mirvakili–Davvaz / Ameri–Norouzi hypotheses; `NAryHyperringHom` requires only `map_haddN'` and `map_mulN'`, not `map_zero'`/`map_one'`. | Exact standing definitions (`1 ∈ S`, `mulN` closure, zero-divisor-free `mulN`, invertible `1 = g(x, y, 1^(n-2))`, strong homomorphisms). | Canonical `NAryHyperstructure` carriers in `PaperLib/.../NAry/Morphism.lean`. | Jointly inhabited on `TernarySign`; automatic preservation laws derived rather than assumed. | FAITHFUL |
| Sec 3 Relation $\sim$ (`main.tex:225-229`) & Thm 3.1 (`main.tex:230-275`) | `fracRel`, `fracRel_iff_mul2`, `fracRel_equivalence`, `fracSetoid` | Arbitrary `CommKrasnerNAryHyperring R m n` and `S : NAryMultSubset R m n`; minus sign restored per `main.tex:237` (Note 3). | `Equivalence (fracRel S)` on $R \times S$, equivalent to $\exists t \in S, t \odot r \odot s' = t \odot r' \odot s$. | `NAryOp.liftSlot`, `add2`, `mul2`, `NAryTuple.pair`. | Counterexample `erratum_fracRel_without_neg_not_refl` disproves reflexivity of the printed unsigned formula on `DiscreteHyper ℤ`. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Sec 3 Construction of $(S^{-1}R, F, G)$ (`main.tex:276-445`) | `HyperringFrac`, `mkFrac`, `instCommKrasnerNAryHyperringHyperringFrac`, `haddN_mkFrac`, `haddN_mkFrac_of_le`, `mulN_mkFrac` | Arbitrary $m, n \ge 2$ without restricting to $m \le n$; `haddN_mkFrac_of_le` additionally proves exact equality with the printed `padConst` formula when $m \le n$. | Well-defined commutative unital Krasner $(m, n)$-hyperring structure on $S^{-1}R$. | `Quotient (fracSetoid S)`, `NAryHyperstructure.ofCommKrasnerHyperring`, `BinarySlice`. | Generalizes from $m \le n$ to all $m, n \ge 2$; inhabited on `TernarySign`; no leaky binary instances on `HyperringFrac`. | GENERALIZES |
| Lem 3.2 (`main.tex:446-532`) | `lemma_11_part1`, `lemma_11_part2`, `lemma_11_part3`, `lemma_11_part4`, `lemma_11_part4_of_le` | Arbitrary `CommKrasnerNAryHyperring R m n` and `S : NAryMultSubset R m n` (with `hmn : m ≤ n` for the padded form `lemma_11_part4_of_le`). | All 4 parts: $0/1 = 0/s = 0$, $r/s = 0 \iff \exists t \in S, g(t, r, 1^{(n-2)}) = 0$, $s/s = 1/1 = 1$, and cancellation of common factor $s^{m-1}$. | `mkFrac`, `HasNAryMul.mulN`, `NAryTuple.pair`, `NAryTuple.padConst`. | Generalizes part (4) to all $m, n \ge 2$ while matching L461 verbatim for $m \le n$; non-vacuous on `TernarySign`. | GENERALIZES |
| Def 3.3 & Thm 3.4 (`main.tex:533-561`) | `naturalMap`, `naturalMapHom`, `naturalMapHom_apply`, `naturalMapHom_zero`, `naturalMapHom_one` | Arbitrary `CommKrasnerNAryHyperring R m n` and `S : NAryMultSubset R m n`. | $\phi(r) = r / 1$ is a strong homomorphism `NAryHyperringHom R (HyperringFrac R m n S) m n` preserving `0` and `1`. | `NAryHyperringHom`, `mkFrac`. | All `Fin` and `Finset.prod` indices verified; inhabited on `TernarySign`. | FAITHFUL |
| Thm 3.5 (`main.tex:562-593`) | `theorem_13_part1`, `naturalMapHom_inv_eq`, `theorem_13_part2`, `theorem_13_part3` | Holds for all $r \in R$, $s \in S$ (the paper's lead-in "nonzero $r/s$" is unnecessary and omitted). | (1) $\phi(s)$ invertible with inverse $1/s$; (2) $\phi(r) = 0 \implies \exists t \in S, g(t, r, 1^{(n-2)}) = 0$; (3) $r/s = G(\phi(r), \phi(s)^{-1}, 1^{(n-2)})$. | `IsInvertible`, `IsInvertible.inv`, `naturalMapHom`, `mkFrac`. | Strictly removes unused non-zero preamble condition; non-vacuous on `TernarySign`. | GENERALIZES |
| Thm 3.6 (`main.tex:594-759`) | `liftOfInvertible`, `liftOfInvertible_mkFrac`, `liftOfInvertible_comp`, `liftOfInvertible_unique`, `theorem_14` | Exact source hypotheses: `k : NAryHyperringHom R₁ R₂ m n` with `∀ s : S, IsInvertible (k s.1)` (no extra `k 0 = 0` or `k 1 = 1` needed). | Unique `h : NAryHyperringHom (HyperringFrac R₁ m n S) R₂ m n` with `h.comp (naturalMapHom S) = k`, given by $h(r/s) = k(r) \odot k(s)^{-1} \odot k(1)$. | `NAryHyperringHom`, `IsInvertible`, `naturalMapHom`, `HyperringFrac`. | Works unconditionally even for homomorphisms with $k(1) \neq 1$ or $k(0) \neq 0$; non-vacuous on `TernarySign`. | FAITHFUL |
| Cor 3.7 (`main.tex:760-772`) | `equivOfCriteria`, `equivOfCriteria_apply`, `corollary_1361` | Exact verbatim hypotheses (i) invertibility of $k(s)$, (ii) kernel condition, (iii) representation $r_2 = g_2(k(r_1), k(s)^{-1}, 1^{(n-2)})$. | Unique isomorphism `h : NAryHyperringEquiv (HyperringFrac R₁ m n S) R₂ m n` with `h.toHom.comp (naturalMapHom S) = k`. | `NAryHyperringEquiv`, `NAryHyperringHom`, `IsInvertible`. | Automatic derivation of $k(0) = 0$ from (iii) at $0$ avoids any extra hypothesis; applied directly to prove Theorem 5.2. | FAITHFUL |
| Thm 3.8 (`main.tex:773-778`) | `theorem_1362` | `IsHyperIntegralDomain R m n` and arbitrary `S : NAryMultSubset R m n` (handles both $0 \in S$ and $0 \notin S$). | `IsHyperIntegralDomain (HyperringFrac R m n S) m n`. | `IsHyperIntegralDomain`, `HyperringFrac`, `NAryMultSubset`. | Verified jointly on `TernarySign` in `ternarySign_intended_domain_nonvacuity`. | FAITHFUL |
| Thm 3.9 (`main.tex:779-784`) | `theorem_15` | `[Nontrivial R]` and `hdom : IsHyperIntegralDomain R m n` with $S = R \setminus \{0\}$ (`hdom.nonZeroMultSubset`); `[Nontrivial R]` ensures standing assumption $1 \in S$. | Every nonzero element of $S^{-1}R$ is invertible. | `IsHyperIntegralDomain.nonZeroMultSubset`, `IsInvertible`, `HyperringFrac`. | `Nontrivial` corresponds directly to standing assumption $1 \in S = R \setminus \{0\}$; verified on `TernarySign`. | FAITHFUL |
| Sec 4 Def $S^{-1}I$ & Thm 4.1 (`main.tex:789-805`) | `localizeHyperideal`, `mem_localizeHyperideal_iff`, `mkFrac_mem_localizeHyperideal_iff`, `theorem_21` | Arbitrary `S : NAryMultSubset R m n` and `I : Hyperideal R m n`. | $S^{-1}I$ is a hyperideal of $S^{-1}R$, and $(I \cap S).\mathrm{Nonempty} \iff S^{-1}I = \top$. | `Hyperideal`, `HyperringFrac`, `mkFrac`. | Jointly checked on `ternarySignS` and `ternarySignP` in `Examples.lean`. | FAITHFUL |
| Thm 4.2 (`main.tex:807-820`) | `localizeHyperideal_comap_naturalMapHom`, `every_hyperideal_extended` | Arbitrary `S : NAryMultSubset R m n` and `J : Hyperideal (HyperringFrac R m n S) m n`. | Every hyperideal $J$ of $S^{-1}R$ equals $S^{-1}B$ for $B = \phi^{-1}(J) = \{r \mid \exists s \in S, r/s \in J\}$. | `Hyperideal.comap`, `localizeHyperideal`, `naturalMapHom`. | Verified non-vacuously on `TernarySign`. | FAITHFUL |
| Lem 4.3 (`main.tex:823-828`) | `lemma_maximal_of_compl_invertible`, `le_of_ne_top_of_compl_invertible` | Repaired by adding properness `hM : M ≠ ⊤` (Note 2) alongside `∀ x ∉ M, IsInvertible x`. | `M.IsMaximal` (and every proper hyperideal is contained in `M`). | `Hyperideal.IsMaximal`, `IsInvertible`. | Counterexample `erratum_lemma_823_counterexample` proves $M = \top$ on `TernarySign` satisfies the unguarded hypothesis while failing `IsMaximal`. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Thm 4.4 (`main.tex:829-857`) | `theorem_unique_maximal_localization` | `P : Hyperideal R m n`, `hP : P.IsPrime`, $S = R \setminus P$ (`hP.complMultSubset`). | `localizeHyperideal hP.complMultSubset P` is the unique maximal hyperideal of $R_P$. | `Hyperideal.IsPrime.complMultSubset`, `Hyperideal.IsMaximal`, `localizeHyperideal`. | Verified jointly on `TernarySign` (`ternarySignP`) in `ternarySign_intended_domain_nonvacuity`. | FAITHFUL |
| Thm 4.5 (`main.tex:858-864`) | `theorem_prime_localization` | `hP : P.IsPrime` and `hdisj : Disjoint (P : Set R) (S : Set R)`. | `(localizeHyperideal S P).IsPrime`. | `Hyperideal.IsPrime`, `localizeHyperideal`. | Verified on `TernarySign` (`ternarySign_localizePrime`). | FAITHFUL |
| Ex 4.6 (`main.tex:865-873`) | `printedHyperF`, `printedOpG`, `example_printed_table_not_distributive`, `TernarySign`, `ternarySign_localizePrime`, `ternarySign_localizePrime_eq_singleton` | Printed table ($g(1, 2, 2) = 2$) disproved via `example_printed_table_not_distributive`; repaired table ($g(1, 2, 2) = 1$) formalized as `TernarySign` (Note 1). | `TernarySign` is a multivalued commutative Krasner $(3, 3)$-hyperring with $S = \{1, 2\}$, $P = \{0\}$ prime, and $S^{-1}P = \{0/1\}$ prime in $S^{-1}R$. | `NAryHyperop.IsDistributive`, `CommKrasnerNAryHyperring`, `localizeHyperideal`. | Both disproof of printed table and full verification of repaired table compiled under standard Lean axioms. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Sec 4 Radical & Lem 4.7 (`main.tex:874-893`) | `Hyperideal.primeRadical`, `Hyperideal.mem_primeRadical_iff_nary`, `lemma_22` | Arbitrary `S : NAryMultSubset R m n` and `I : Hyperideal R m n`. | `(localizeHyperideal S I).primeRadical = localizeHyperideal S I.primeRadical` (with Ameri–Norouzi $n$-ary radical formula proved in `Hyperideal.lean`). | `Hyperideal.primeRadical`, `localizeHyperideal`. | Krull's prime existence proved via Zorn's lemma in `Hyperideal.lean`; non-vacuous on `TernarySign`. | FAITHFUL |
| Sec 4 Primary & Thm 4.8 (`main.tex:896-907`) | `Hyperideal.IsPrimary`, `Hyperideal.IsPrimary.isPrime_primeRadical`, `theorem_primary_localization` | `hP : P.IsPrimary` and `hdisj : Disjoint (P : Set R) (S : Set R)`. | `(localizeHyperideal S P).IsPrimary` (Ameri–Norouzi Thm 4.28 also proved in `Hyperideal.lean`). | `Hyperideal.IsPrimary`, `Hyperideal.primeRadical`, `localizeHyperideal`. | Verified jointly on `TernarySign` in `ternarySign_intended_domain_nonvacuity`. | FAITHFUL |
| Sec 4 2-Absorbing & Thm 4.9 (`main.tex:909-917`) | `Hyperideal.IsTwoAbsorbing`, `theorem_twoAbsorbing_localization` | `hP : P.IsTwoAbsorbing` and `hdisj : Disjoint (P : Set R) (S : Set R)`. | `(localizeHyperideal S P).IsTwoAbsorbing`. | `Hyperideal.IsTwoAbsorbing`, `localizeHyperideal`. | Coordinate-0 absorption of witness $t \in S$ yields a complete proof for all $n \ge 2$; verified on `TernarySign`. | FAITHFUL |
| Sec 5 Quotient & Lem 5.1 (`main.tex:920-934`) | `QuotientHyperring`, `quotientMultSubset`, `zero_not_mem_quotientMultSubset_of_disjoint` | `S : NAryMultSubset R m n`, `I : Hyperideal R m n` (with `Disjoint S I` giving $0 \notin \bar{S}$ and nontriviality). | $\bar{S} = \{f(s, I, 0^{(m-2)}) \mid s \in S\}$ is an $n$-ary multiplicative subset of $R/I$, avoiding $0$ when $S \cap I = \varnothing$. | `NAryHyperstructure.QuotientHyperring`, `NAryMultSubset.map`. | Generalizes multiplicative closure to all $I$ and isolates `Disjoint S I` to $0 \notin \bar{S}$ and nontriviality. | GENERALIZES |
| Thm 5.2 (`main.tex:935-967`) | `quotientToLocalizedQuotientHom`, `quotientLocalizationEquiv`, `quotientLocalizationEquiv_mkFrac`, `theorem_1363` | Arbitrary `S : NAryMultSubset R m n` and `I : Hyperideal R m n` (holds even without `Disjoint S I`; disjointness yields nontriviality on both sides). | Explicit isomorphism $\bar{S}^{-1}(R/I) \cong S^{-1}R / S^{-1}I$ via Corollary 3.7, mapping $(r + I)/(s + I) \mapsto (r/s) + S^{-1}I$. | `NAryHyperringEquiv`, `QuotientHyperring`, `HyperringFrac`, `equivOfCriteria`. | Strictly generalizes by removing unnecessary `Disjoint S I` hypothesis while following the paper's Corollary 3.7 proof verbatim. | GENERALIZES |
| Ex 5.3 (`main.tex:971-980`) | `example_prime_quotient_multSubset_eq`, `example_prime_residue_hyperfield` | `P : Hyperideal R m n`, `hP : P.IsPrime`, $S = R \setminus P$. | $\bar{S} = (R/P) \setminus \{0\}$, $\bar{S}^{-1}(R/P)$ is an $n$-ary hyperintegral domain in which every nonzero element is invertible, and $\bar{S}^{-1}(R/P) \cong R_P / P R_P$. | `Hyperideal.isPrime_iff_quotient_domain`, `theorem_1362`, `theorem_15`, `theorem_1363`. | Ameri–Norouzi Thm 4.6 proved in `Quotient.lean`; connects directly to `theorem_1362`, `theorem_15`, and `theorem_1363`. | FAITHFUL |
| Ex 5.4 (`main.tex:981-985`) | `example_nested_prime_multSubset_eq`, `example_nested_prime_equiv`, `example_nested_prime_equiv_mkFrac` | `Q ≤ P` and `hP : P.IsPrime` (primality of $Q$ is not needed for the isomorphism, so omitting it strictly generalizes). | $P/Q$ is prime in $R/Q$, $\bar{S} = (R/Q) \setminus (P/Q)$, and $(R/Q)_{P/Q} \cong R_P / Q R_P$. | `Hyperideal.IsPrime.mapQuotient`, `quotientLocalizationEquiv`. | Generalizes from prime $Q \subseteq P$ to arbitrary hyperideal $Q \subseteq P$ with $P$ prime. | GENERALIZES |

## Verification

All modules compile cleanly under Lean `v4.36.0` (`module` system) using only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2205_15070
```
