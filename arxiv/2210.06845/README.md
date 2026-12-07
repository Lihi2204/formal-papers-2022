# The Fine-Grained Complexity of Graph Homomorphism Parameterized by Clique-Width

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *The Fine-Grained Complexity of Graph Homomorphism
Parameterized by Clique-Width* (`arXiv:2210.06845`, ICALP 2022) by Robert Ganian, Thekla Hamm,
Viktoriia Korchemna, Karolina Okrasa, and Kirill Simonov, in `namespace Papers.arxiv_2210_06845`.

## Source & Attribution

- **Title**: *The Fine-Grained Complexity of Graph Homomorphism Parameterized by Clique-Width*
- **Author(s)**: Robert Ganian, Thekla Hamm, Viktoriia Korchemna, Karolina Okrasa, Kirill Simonov
- **Copyright**: Robert Ganian, Thekla Hamm, Viktoriia Korchemna, Karolina Okrasa, Kirill Simonov
- **Source**: https://arxiv.org/abs/2210.06845 (`arXiv:2210.06845v1`); DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.66; Published (cs.CC, DOI 10.4230/LIPIcs.ICALP.2022.66)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Cslib.Complexity.SETH` (Impagliazzo–Paturi Strong Exponential Time Hypothesis on multi-tape
    Turing machines, from `CslibFrontier`), passed explicitly as a `Prop` hypothesis on all
    SETH-conditioned lower bounds (`thm_q_exists`, `thm_lower_bound_homoext`,
    `thm_lower_bound_homo`, `thm_main`, `thm_main_with_conjecture`, `cor_projective_core`).
  - `Papers.arxiv_2210_06845.PrimeProjectiveConjecture` (Conjecture 1, `con:prime-projective`),
    defined as an explicit `Prop` in `Defs.lean` and passed as a hypothesis exclusively in
    `thm_main_with_conjecture` (`cor_projective_core` and the algorithmic upper bounds are
    unconditional of Conjecture 1).

## Overview of Modules and Results

### Shared `PaperLib` Foundations (`PaperLib/`)

- `PaperLib/Combinatorics/SimpleGraph/SignatureSet.lean`: symmetric graphs possibly with loops
  (`SymmGraph`), common-neighborhood signature sets $\mathcal{S}(H)$ (`SignatureSets`), maximal
  witnesses $\mathcal{M}(H)$ (`MaxWitnesses`), signature number $s(H)$ (`signatureNumber`),
  double-signature involution $S_H(S_H(A)) = A$, sharp bound $s(H) \le 2^{|V(H)|} - 2$ with equality
  iff $H = K_n$, homomorphism cores (`IsHomCore`), ramified graphs, and core bound
  $|V(H)| \le s(H)$.
- `PaperLib/Combinatorics/SimpleGraph/SymmGraphProduct.lean`: categorical direct (tensor) products
  of symmetric graphs, homomorphic universal property, $n$-ary product associativity/splitting, and
  multiplicativity $s(\prod_i H_i) = \prod_i s(H_i)$.
- `PaperLib/Combinatorics/SimpleGraph/DirectProductFactorization.lean`: prime symmetric graphs,
  existence and uniqueness of prime direct-product factorizations (`exists_isPrimeFactorization`,
  `isPrimeFactorization_unique`) for finite connected non-bipartite symmetric graphs via Lovász's
  homomorphism-counting algebra.
- `PaperLib/Combinatorics/SimpleGraph/ProjectiveCore.lean`: structural properties of direct-product
  factors of connected non-trivial cores (`IsSymmCore.factor_properties`), idempotent polymorphisms,
  projective graphs (`IsProjectiveGraph`), and Greenwell–Lovász projectivity of $K_3$
  (`isProjectiveGraph_completeGraph_fin_three`).
- `PaperLib/Computability/ParameterizedComplexity/BaseExpTime.lean`: base-exponential parameterized
  running time $\mathcal{O}^*(b^{\mu(x)})$ (`DecidableInBaseExpTime`) on multi-tape Turing machines,
  finite-intersection closure, additive/linear reduction transfers, explicit-table $q$-\textsc{CSP}-$B$
  (`QCSPB`), and Lampis's (2020) fine-grained SETH hardness theorem
  (`SETH.exists_not_decidableInBaseExpTime_qcspb`).

### Paper Formalization (`Papers/arxiv_2210_06845/`)

- `Defs.lean`: problem carriers and encodings (`HomProblem`, `HomGivenCw`, `HomExtProblem`,
  `CwInput`, `encCwInput`, `encHomExtInst`), Sections 2 & 4 observations (`obs_trivial_cores`,
  `obs_st_mst`, `obs_sh_reverse`, `obs_sh_bound`, `obs_sh_mh`, `obs_sh_cores`,
  `obs_subgraph_s_bound`, Theorem 8 `thm:prime-factorization` / `thm_prime_factorization`,
  `obs_homo_products`, `obs_s1_times_s2`, `obs_core_factors`), the Figure 1 wheel-graph separation
  $s(K_3) = 6 < 7 \le s(W_6)$ (`fig1_wheelGraph6_core_and_signature_gap`), $H_i$-idempotency,
  $H_i$-projectivity (`IsFactorProjective`), and Conjecture 1 (`con:prime-projective` /
  `PrimeProjectiveConjecture`).
- `GridScan.lean`, `GridOps.lean`, `GridVM.lean`, `DpTransitions.lean`, `DpCompiler.lean`,
  `Algorithm.lean`: multi-dimensional base-$B$ grid scan algebra, multi-tape Turing machine GridVM
  interpreter, live-label dynamic programming transitions (`leaf`, `union`, `join`, `relabel`),
  two-pass RPN compiler, and Theorem 1 (`thm:algorithm-main` / `thm_algorithm_main`:
  $\mathcal{O}^*(s(H)^{\mathrm{cw}(G)})$) together with Corollary 10 (`cor:algorithm-factors` /
  `cor_algorithm_factors`, `cor_algorithm_factors_sup`:
  $\mathcal{O}^*((\max_i s(H_i))^{\mathrm{cw}(G)})$).
- `Gadgets.lean`: proper pair sets (`IsProperPairSet`), implication sets $S_{a,b}$
  (`implicationSet`), $(S, w, w')$-gadgets (Lemma 15 `lem:non-projective-s-gadget` /
  `lem_non_projective_s_gadget`), and $t$-OR-gadgets (Lemma 16 `lem:non-projective_or_gadget` /
  `lem_non_projective_or_gadget`).
- `HomoExt.lean` & `HomoExtNote.lean`: Theorem 13 (`thm:homoextiffhomo`) polynomial-time reduction
  $(G', h') \mapsto G$ from $\textsc{HomExt}(H)$ to $\textsc{Hom}(H)$ (`homoExtToHom`,
  `thm_homoextiffhomo_equiv`), sharp linear clique-width bound
  $\mathrm{cw}(G) \le \mathrm{lcw}(G) \le \mathrm{lcw}(G') + |V(H)| + 1$
  (`thm_homoextiffhomo_lcw`), general tree clique-width bound
  $\mathrm{cw}(G) \le (|V(H)| + 1) \cdot \mathrm{cw}(G') + |V(H)|$ (`thm_homoextiffhomo_cw_mul`),
  and the cograph witness `not_homoExt_cw_le_cw_add_card` (`HomoExtNote.lean`).
- `ReductionSetup.lean`, `ReductionLayout.lean`, `Reduction.lean`, `ReductionPoly.lean`,
  `ReductionCw.lean`: Section 5.2 fixed-stride gadget assembly `RedSetup.qcspToHomExt`, forward and
  backward equivalence (Claim 18 `claim:equiv-forward` / `RedSetup.claim_equiv_forward`,
  Claim 19 `claim:equiv-backward` / `RedSetup.claim_equiv_backward`), polynomial-time construction
  (`RedSetup.computableInPolyTime_qcspToHomExt`), and linear clique-width bound
  $\mathrm{lcw}(G_\varphi) \le n + f(\varepsilon, |V(H)|)$ (Claim 20 `claim:cw-bound` /
  `RedSetup.claim_cw_bound`).
- `Hardness.lean`: Theorem 17 (`thm:q-exists` / `thm_q_exists`), Theorem 14
  (`thm:lower-bound-homoext` / `thm_lower_bound_homoext`), Theorem 2 (`thm:lower-bound-homo` /
  `thm_lower_bound_homo`), Theorem 21 (`thm:main` / `thm_main`), Theorem 22
  (`thm:main-with-conjecture` / `thm_main_with_conjecture`), Corollary 23 (`cor_projective_core`),
  and the joint non-vacuity theorem `nonvacuity_wheelGraph6_k3` on $W_6$ with projective core $K_3$.

## Formalization Notes

- **Theorem 13 (`thm:homoextiffhomo`, `main-homocliquewidth.tex:556, 581-586`, `arXiv:2210.06845`)**:
  Theorem 13 (`thm:homoextiffhomo`) states that for a fixed non-trivial core $H$, an instance
  $(G', h')$ of $\textsc{HomExt}(H)$ can be transformed in polynomial time into an equivalent
  instance $G$ of $\textsc{Hom}(H)$ by adding a disjoint copy $\hat{H}$ of $H$ and connecting each
  $v \in \mathrm{dom}(h')$ to $N_{\hat{H}}(h'(v))$, claiming the general tree clique-width
  inequality $\mathrm{cw}(G) \le \mathrm{cw}(G') + |V(H)|$ for the graph $G$ produced by this
  construction. In a general binary `.union` clique-width tree, however, pending `.join` operations
  above a disjoint union act uniformly on all vertices sharing a label, preventing vertices of $G'$
  with distinct precoloring neighborhoods in $\hat{H}$ from collapsing into a single label without
  multiplicative label blowup. Thus, the refuted inequality applies specifically to the graph $G$
  constructed in the proof of Theorem 13 (`thm:homoextiffhomo`). In `HomoExtNote.lean`,
  `Papers.arxiv_2210_06845.not_homoExt_cw_le_cw_add_card` proves under standard Lean axioms that
  for the non-trivial core $H = K_3$ ($|V(K_3)| = 3$) and the cograph
  $G' = \bowtie_{b \in \mathrm{Fin}\ 30} (2 K_2)$ ($\mathrm{cw}(G') \le 2$), there is a precoloring
  $h'$ such that the constructed graph $G$ satisfies
  $\mathrm{cw}(G) \ge 6 > 5 \ge \mathrm{cw}(G') + |V(K_3)|$. In `HomoExt.lean`, we prove both
  sharp valid forms of Theorem 13 (`thm:homoextiffhomo`):
  1. `Papers.arxiv_2210_06845.thm_homoextiffhomo_lcw`: the additive linear clique-width bound
     $\mathrm{cw}(G) \le \mathrm{lcw}(G) \le \mathrm{lcw}(G') + |V(H)| + 1$, which suffices directly
     for Theorem 2 (`thm:lower-bound-homo` / `thm_lower_bound_homo`) because Section 5.2 (Claim 20
     `claim:cw-bound` / `RedSetup.claim_cw_bound`) bounds the linear clique-width of $G_\varphi$ by
     $n + \mathcal{O}_{H, \varepsilon}(1)$; and
  2. `Papers.arxiv_2210_06845.thm_homoextiffhomo_cw_mul`: the general tree clique-width bound
     $\mathrm{cw}(G) \le (|V(H)| + 1) \cdot \mathrm{cw}(G') + |V(H)|$ on arbitrary input graphs.
