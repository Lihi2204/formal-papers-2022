# Classification and Count of Binary Linear Complementary Dual Group Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in *Classification and count of binary linear
complementary dual group codes* (`arXiv:2201.08548v1`) by Ankan Shaw, Sanjit Bhowmick, and Satya
Bagchi.

## Formalization Notes

1. **Primitive-root condition for the $n = pq$ enumeration formula (Section 4, fifth theorem (Theorem 4.5), `main.tex`, lines 291–299, `arXiv:2201.08548v1`)**:
   - **Note**: For a cyclic group $\mathcal{G}$ of order $n = pq$ where $p, q$ are odd primes, $n \nmid (2^l + 1)$ for all $l \in \mathbb{N}$, $p \mid (2^l + 1)$ for some $l \in \mathbb{N}$, and $q \nmid (2^m + 1)$ for all $m \in \mathbb{N}$, the preprint states that the number of nonzero binary LCD cyclic group codes in $\mathbb{F}_2\mathcal{G}$ is $2^{(t/2 + 1)} - 1$. In the preprint's proof, $C_q$ is treated as the unique nonzero $2$-cyclotomic coset closed under negation modulo $n$. However, the elements $x \in \mathbb{Z}_{pq}$ with $\gcd(x, pq) = q$ form $(p - 1) / \operatorname{ord}_p(2)$ distinct $2$-cyclotomic cosets modulo $pq$, each of size $\operatorname{ord}_p(2)$ and each closed under negation modulo $pq$. Thus there are $1 + (p - 1)/\operatorname{ord}_p(2)$ self-negate cosets in total (which equals $2$ if and only if $2$ is a primitive root modulo $p$, i.e., $\operatorname{ord}_p(2) = p - 1$).
   - **Concrete counterexample (`p = 17`, `q = 7`, `n = 119`)**: Take $p = 17$ ($17 \mid 2^4 + 1$, $\operatorname{ord}_{17}(2) = 8 < 16$) and $q = 7$ ($7 \nmid 2^m + 1$ for all $m \in \mathbb{N}$), so $n = 119$ satisfies $119 \nmid (2^l + 1)$ for all $l \in \mathbb{N}$. Modulo $119$, there are $t = 9$ cyclotomic cosets, of which $3$ ($C_0$, $C_7$, and $C_{21}$) are self-negate and $6$ form $3$ conjugate pairs, yielding $2^{(9 + 3)/2} - 1 = 63$ nonzero LCD cyclic group codes in $\mathbb{F}_2\mathbb{Z}_{119}$, whereas $2^{\lfloor 9/2 \rfloor + 1} - 1 = 31 \ne 63$. Formalized in `Papers.arxiv_2201_08548.counterexample_theorem_4_5_mod_one_nineteen` (`Papers/arxiv_2201_08548/AbelianAndCyclic.lean`).
   - **Formalization**: Adding $\operatorname{ord}_p(2) = p - 1$ yields the exact count $2^{t/2 + 1} - 1$ (`Papers.arxiv_2201_08548.card_nonzero_isLCDGroupCode_pq_one_dvd`), and in general without the primitive-root hypothesis the exact count is $2^{(t + 1 + (p - 1)/\operatorname{ord}_p(2))/2} - 1$ (`Papers.arxiv_2201_08548.card_nonzero_isLCDGroupCode_pq_one_dvd_general`).

2. **General divisor-set characterization of negation-closed $2$-cyclotomic cosets (Section 4, final theorem (Theorem 4.7), `main.tex`, lines 309–339, `arXiv:2201.08548v1`)**:
   - **Note**: For a cyclic group $\mathcal{G}$ of odd order $n$ satisfying $n \nmid (2^m + 1)$ for all $m \in \mathbb{N}$, the preprint defines
     $$U = \{d_1 : n = d_1 \cdot d_2 \text{ and } d_1 \nmid (2^l + 1) \text{ for all } l \in \mathbb{N} \text{ and } d_2 \mid (2^m + 1) \text{ for some } m \in \mathbb{N}\}$$
     and $\mathcal{S}' = \{C_i : i \in U\}$, claiming that $t_1 = |\mathcal{S}'|$ is the number of $2$-cyclotomic cosets closed under negation modulo $n$ and that the number of nonzero binary LCD cyclic group codes in $\mathbb{F}_2\mathcal{G}$ is $2^{(t + t_1)/2} - 1$. However, for any $x \in \mathbb{Z}_n$ with $d_1 = \gcd(n, x)$ and $d_2 = n / d_1$, the coset $C_x$ is closed under negation modulo $n$ if and only if $n \mid x(2^m + 1)$ for some $m \in \mathbb{N}$, i.e., if and only if $d_2 \mid (2^m + 1)$ for some $m \in \mathbb{N}$, regardless of whether $d_1$ also divides $2^l + 1$ for some $l \in \mathbb{N}$; moreover, each such divisor $d_1$ accounts for $\varphi(d_2) / \operatorname{ord}_{d_2}(2)$ distinct cosets $C_x$ with $\gcd(n, x) = d_1$ (which can exceed $1$, as at $n = 119$ where $d_1 = 7$ yields both $C_7$ and $C_{21}$).
   - **Concrete counterexample (`n = 15`)**: Take $n = 15 = 3 \cdot 5$, which is odd and satisfies $15 \nmid (2^m + 1)$ for all $m \in \mathbb{N}$ (as $(2^m + 1) \bmod 15 \in \{2, 3, 5, 9\}$). Modulo $15$, there are $t = 5$ cyclotomic cosets: $C_0 = \{0\}$, $C_1 = \{1, 2, 4, 8\}$, $C_3 = \{3, 6, 12, 9\}$, $C_5 = \{5, 10\}$, and $C_7 = \{7, 14, 13, 11\}$. Because $3 \mid (2^1 + 1)$ and $5 \mid (2^2 + 1)$, the three cosets $C_0, C_3, C_5$ are all closed under negation while $\{C_1, C_7\}$ forms one conjugate pair, giving $2^{(5 + 3)/2} - 1 = 15$ nonzero LCD cyclic group codes in $\mathbb{F}_2\mathbb{Z}_{15}$. By contrast, the preprint's set $U$ excludes both $3$ and $5$, leaving $U = \{15\}$, $\mathcal{S}' = \{C_0\}$, $t_1 = 1$, and $2^{(5 + 1)/2} - 1 = 7 \ne 15$. Formalized in `Papers.arxiv_2201_08548.counterexample_theorem_4_7_mod_fifteen` (`Papers/arxiv_2201_08548/AbelianAndCyclic.lean`).
   - **Formalization**: Defining $U_{\mathrm{sharp}} = \{d \in \mathbb{N} : d \mid n \wedge \exists m \in \mathbb{N},\ (n / d) \mid (2^m + 1)\}$ (`sharpU n`) and $t_1 = |\{C_x : \gcd(n, x) \in U_{\mathrm{sharp}}\}| = \sum_{d \in U_{\mathrm{sharp}}} \varphi(n / d) / \operatorname{ord}_{n / d}(2)$ (`sharpSelfNegCosetCount n`) yields the exact count $2^{(t + t_1)/2} - 1$ for every odd $n$. Formalized in `Papers.arxiv_2201_08548.card_nonzero_isLCDGroupCode_odd` (`Papers/arxiv_2201_08548/AbelianAndCyclic.lean`).

3. **Trivial subgroup case in the even-order non-MDS criterion (Section 6, second theorem (Theorem 6.2), `main.tex`, lines 399–415, `arXiv:2201.08548v1`)**:
   - **Note**: For an even-order group $\mathcal{G}$ and an LCD group code $\mathcal{C} = e\mathbb{F}_2\mathcal{G}$ with component set $M$, the preprint states that if $M$ or $M \cup \{g_0\}$ forms a subgroup of $\mathcal{G}$, then $\mathcal{C}$ cannot be MDS. While the second branch ($g_0 \notin M$ and $M \cup \{g_0\} \le \mathcal{G}$) holds unconditionally, in the first branch ($M \le \mathcal{G}$) taking the trivial subgroup $M = \{g_0\}$ gives $e = 1$ and $\mathcal{C} = \mathbb{F}_2\mathcal{G}$ of parameters $[|\mathcal{G}|, |\mathcal{G}|, 1]$, which is LCD and satisfies $|\mathcal{G}| - k + 1 = 1 = d$ (MDS). In the preprint's proof, the dual code $\mathcal{C}^\perp = (1 - e)\mathbb{F}_2\mathcal{G}$ is assumed to have minimum distance $d^\perp = k + 1$ and support bound $|M|$, which holds for proper codes $\mathcal{C} \subsetneq \mathbb{F}_2\mathcal{G}$ ($M \ne \{g_0\}$).
   - **Concrete counterexample (`G = Multiplicative (ZMod 2)`, `M = {1}`)**: For $\mathcal{G} = \mathbb{Z}_2$ (even order $2$) and $M = \{1\}$, $e = 1$ generates the full $[2, 2, 1]$ group code $\mathbb{F}_2\mathbb{Z}_2$, which is both LCD and MDS. Formalized in `Papers.arxiv_2201_08548.counterexample_theorem_6_2_mod_two` (`Papers/arxiv_2201_08548/DimensionDistanceMDS.lean`).
   - **Formalization**: Requiring $\mathcal{C} \ne \top$ (equivalently $M \ne \{1\}$) in the $M \le \mathcal{G}$ branch makes the statement hold for every even-order group $\mathcal{G}$. Formalized in `Papers.arxiv_2201_08548.not_isMDS_of_even_card_subgroup_of_ne_top` and `Papers.arxiv_2201_08548.not_isMDS_of_even_card_insert_one_subgroup` (`Papers/arxiv_2201_08548/DimensionDistanceMDS.lean`).

## Source & Attribution

- **Title**: *Classification and count of binary linear complementary dual group codes*
- **Author(s)**: Ankan Shaw, Sanjit Bhowmick, Satya Bagchi
- **Copyright**: Copyright © 2022 Ankan Shaw, Sanjit Bhowmick, Satya Bagchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.08548 (`arXiv:2201.08548v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, and examples in the compiled text
of `arXiv:2201.08548v1` (Sections 1–7) are formalized inside `namespace Papers.arxiv_2201_08548`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without
`sorry` or additional axioms.

All coding-theoretic and algebraic structures are stated on shared library carriers:
- Binary group algebras `MonoidAlgebra (ZMod 2) G` for finite groups `G`;
- Linear codes `TauCeti.LinearCode (ZMod 2) (Fin n)`, Euclidean duals `Submodule.euclideanDual`,
  and Hamming distances `TauCeti.hammingNorm` / `Set.hammingMinDist`;
- Linear complementary dual codes `Submodule.IsLCD`, cyclic codes `TauCeti.IsCyclicCode`, and
  maximum distance separable codes `TauCeti.IsMDS`.

Three compiled-source statements in `arXiv:2201.08548v1` require mild refinements to hold in full
generality: the $n = pq$ cyclic counting formula when $2$ is not a primitive root modulo $p$
(Section 4), the general odd-order cyclic counting divisor set (Section 4), and the even-order
non-MDS criterion for subgroup-supported idempotents (Section 6). All three are documented in
`## Formalization Notes`, accompanied by concrete Lean counterexamples and sharp repaired
theorems.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2201_08548/Basic.lean` | Sections 1–2 | `IsGroupCode`, `rightIdealGen`, `adjoint`, `IsSelfAdjoint`, `groupInner`, `groupDual`, `IsLCDGroupCode`, `coordEquiv`, `isLCDGroupCode_iff_map_coordEquiv_isLCD`, `isLCD_iff_gram_isUnit`, `isLCDGroupCode_iff_gramMatrix_isUnit`, `isLCDGroupCode_iff_exists_selfAdjoint_idempotent`, `rightIdealGen_eq_iff_of_isIdempotent_isSelfAdjoint`, `not_mem_support_of_orderOf_eq_two`, `isLCDGroupCode_of_subgroup_odd_card`, `odd_card_of_isLCDGroupCode_subgroup` |
| `Papers/arxiv_2201_08548/AbelianAndCyclic.lean` | Sections 3–4 | `not_mem_support_of_even_orderOf`, `polyQuotAlgEquiv`, `groupCodeCyclicCodeOrderIso`, `groupCodeCyclicCodeOrderIsoPowTwo`, `no_nontrivial_cyclic_isLCD_pow_two`, `cyclotomicCoset`, `cyclotomicCoset_subset_support_of_nonempty_inter`, `card_nonzero_isLCDGroupCode_of_dvd_two_pow_add_one`, `seven_not_dvd_two_pow_add_one`, `exists_prime_not_dvd_two_pow_add_one`, `card_nonzero_isLCDGroupCode_prime_pow`, `cyclotomicCoset_neg_closed_pq`, `cyclotomicCoset_not_neg_closed_pq`, `card_nonzero_isLCDGroupCode_pq_one_dvd_general`, `card_nonzero_isLCDGroupCode_pq_one_dvd`, `card_nonzero_isLCDGroupCode_pq_none_dvd`, `card_nonzero_isLCDGroupCode_odd`, `counterexample_theorem_4_5_mod_one_nineteen`, `counterexample_theorem_4_7_mod_fifteen` |
| `Papers/arxiv_2201_08548/DimensionDistanceMDS.lean` | Sections 5–7 | `finrank_rightIdealGen_of_subgroup`, `hammingMinDist_rightIdealGen_of_subgroup`, `finrank_rightIdealGen_of_insert_one_subgroup`, `hammingMinDist_rightIdealGen_of_insert_one_subgroup`, `isCoatom_iff_isMDS_of_insert_one_subgroup`, `not_isMDS_of_even_card_insert_one_subgroup`, `not_isMDS_of_even_card_subgroup_of_ne_top`, `counterexample_theorem_6_2_mod_two`, `example_zmod_nine`, `example_perm_three_subgroup`, `example_perm_three_non_mds` |
| `Papers/arxiv_2201_08548.lean` | All | Re-exports all three submodules |
