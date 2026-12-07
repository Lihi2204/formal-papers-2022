# The Composition Complexity of Majority

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2022.19`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of **The Composition Complexity of Majority** by Victor Lecomte, Prasanna Ramakrishnan, and Li-Yang Tan (LIPIcs CCC 2022), establishing the optimal $\Omega(\frac{n}{k}\log k)$ lower bound on the $k$-composition complexity of the majority function $\mathrm{MAJ}_n$ and its $\Omega(n \log n)$ corollary for bounded-width branching programs. All proofs are completely verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Source & Attribution

- **Title**: *The Composition Complexity of Majority*
- **Author(s)**: Victor Lecomte, Prasanna Ramakrishnan, and Li-Yang Tan
- **Copyright**: Copyright © Victor Lecomte, Prasanna Ramakrishnan, and Li-Yang Tan (retained under CC BY 4.0).
- **Source**: `lipics-ccc-2022-19`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.19; LIPIcs CCC 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/lipics-ccc-2022-19.lean` — Top-level umbrella re-exporting all submodules.
- `Papers/lipics-ccc-2022-19/Defs.lean` — Core definitions and API: bit updates/flips (Def. 5), $k$-locality (Def. 6), $k$-composition complexity $\mathrm{CC}_k(f)$ (Defs. 1 & 7), self-containing families (Def. 9), bit-valued mutual information and binary entropy (Defs. 14, 15, 19), Hamming weight $\mathrm{HW}_n$ (Def. 21), majority $\mathrm{MAJ}_n$ (Def. 25), and parity.
- `Papers/lipics-ccc-2022-19/InfoTheory.lean` — Section 2.3 information-theoretic facts (Facts 16, 17, 18, 20), Pinsker quadratic upper bound $H_2(p) \le 1 - 2(1/2 - p)^2$, coordinate subadditivity, and mutual information bounds on `Cslib.Probability.PMF`.
- `Papers/lipics-ccc-2022-19/LocalityAndRegularization.lean` — Trivial lower bound, $O(n/k)$ parity upper bound, $O((n/k)\log k)$ upper bounds for $\mathrm{HW}_n$ and $\mathrm{MAJ}_n$, Fact 10, Lemma 11, Corollary 12, and the $q = 1$ warmup Proposition 29.
- `Papers/lipics-ccc-2022-19/BranchingProgram.lean` — Reduction from arbitrary (non-oblivious) bounded-width `PaperLib.DecisionBranchingProgram` to $k$-local composition complexity (Section 1.2.1), plus an explicit witness branching program computing $\mathrm{MAJ}_n$.
- `Papers/lipics-ccc-2022-19/BinomialBoundary.lean` — Central Hamming-weight window `centralWindow`, exact binomial layer sizes, $|D| \ge 2^n / (n + 1)$, and unimodal boundary-flip probability bound $\Pr_{\mathbf{X} \sim D}[\mathbf{X}^{\oplus i} \notin D] \le 2 / (2R + 2) \le 1 / R$.
- `Papers/lipics-ccc-2022-19/KeyLemma.lean` — Partial-function key lemma (Lemma 26, explicit constant $C_0 = 16$), total-function key lemma (Lemma 22), Corollary 23, and Corollary 27 (explicit constant $C = 17$).
- `Papers/lipics-ccc-2022-19/HammingWeight.lean` — Optimal composition complexity lower bound for $\mathrm{HW}_n$ (Theorem 24, explicit constant $1/54$), tight $\Theta(\frac{n}{k}\log k)$ characterization, and non-vacuity witness.
- `Papers/lipics-ccc-2022-19/Majority.lean` — Composition complexity lower bound for $\mathrm{MAJ}_n$ (Theorem 28, explicit constant $1/123$), main theorem for $k \le n^{1-\epsilon}$ (Theorem 2), $\Omega(n \log n)$ bounded-width branching program lower bound for $\mathrm{MAJ}_n$ (Theorem 3), and non-vacuity witnesses.

## Main Results Mapping

| Paper Label | Source (`paper.md`) | Lean Declaration (`Papers.lipics_ccc_2022_19.*`) | Module | Notes |
|---|---|---|---|---|
| Defs. 1, 7 | L40, L172 | `HasComposition`, `compositionComplexity` | `Defs.lean` | $k$-composition complexity $\mathrm{CC}_k(f)$ |
| Def. 5 | L168 | `updateBit`, `flipBit` | `Defs.lean` | $x^{(i \mapsto b)}$ and $x^{\oplus i}$ |
| Def. 6 | L171 | `IsKLocal`, `isKLocal_iff_exists_card_eq` | `Defs.lean` | Equivalence with exact size $k$ for $k \le n$ |
| Def. 9 | L182 | `IsSubfunction`, `IsSelfContaining` | `Defs.lean` | Subfunction & self-containing families |
| Fact 10 | L183 | `isSelfContaining_hammingWeight`, `isSelfContaining_majority` | `LocalityAndRegularization.lean` | Both $\mathrm{HW}_n$ and $\mathrm{MAJ}_n$ are self-containing |
| Lemma 11 | L184 | `lemma_11_bounded_queryCount` | `LocalityAndRegularization.lean` | Regularizes query count to $\le \lfloor mk/n \rfloor$ |
| Corollary 12 | L188 | `corollary_12_reduction` | `LocalityAndRegularization.lean` | Reduction to bounded query degree |
| Defs. 14, 15, 19 | L197, L207, L232 | `Cslib.Probability.PMF.{entropy, conditionalEntropy}`, `mutualInfo`, `binEntropy` | `Defs.lean` | Reuses canonical bit-valued PMF entropy |
| Facts 16, 17, 18, 20 | L219–L233 | `entropy_bounds_fact16`, `entropy_eq_log_card_iff`, `entropy_pair_le_add`, `entropy_pair_eq_add_iff`, `conditionalEntropy_pair_le_add`, `conditionalEntropy_map_eq_zero`, `conditionalEntropy_le_of_comp`, `mutualInfo_symm` | `InfoTheory.lean` | Full Section 2.3 information-theory toolkit |
| Def. 21 | L241 | `hammingWeight` | `Defs.lean` | Hamming weight $\mathrm{HW}_n$ |
| Def. 25 | L324 | `majority` | `Defs.lean` | Majority $\mathrm{MAJ}_n(x) = 1 \iff |x| \ge n/2$ |
| Sec. 1.1 & 3 upper/trivial bounds | L42, L46, L243 | `le_mul_compositionComplexity_of_forall_dependsOn`, `compositionComplexity_parity_le`, `compositionComplexity_hammingWeight_le`, `compositionComplexity_majority_le` | `LocalityAndRegularization.lean` | Trivial $n/k$ lower bound; $O(n/k)$ parity and $O((n/k)\log k)$ HW/MAJ upper bounds |
| Proposition 29 | L580 | `proposition_29_baby_recovery`, `proposition_29_baby_mutualInfo` | `LocalityAndRegularization.lean` | $q = 1$ warmup: exact recovery and $\mathbf{I}[\mathbf{X}_i : g(\mathbf{X})] = 1$ |
| Lemma 26 | L395, L572 | `lemma_26_partial_key_lemma` | `KeyLemma.lean` | Explicit constant $C_0 = 16$ |
| Lemma 22 | L119, L255 | `lemma_22_total_key_lemma` | `KeyLemma.lean` | Deduced from Lemma 26 with $D = \{0,1\}^n$ |
| Corollary 23 | L263 | `corollary_23_hammingWeight_bounded_queryCount` | `KeyLemma.lean` | $m \ge n \cdot 2^{-16q}$ |
| Corollary 27 | L414 | `corollary_27_partial_bounded_queryCount`, `corollary_27_exists_const` | `KeyLemma.lean` | Explicit constant $C = 17$ |
| Theorem 24 | L304 | `theorem_24_hammingWeight_lower_bound`, `theorem_24_hammingWeight_asymptotic`, `theorem_hammingWeight_tight` | `HammingWeight.lean` | Explicit constant $1/54$ for all $n \ge 2, k \ge 1$ |
| Theorem 28 | L448 | `theorem_28_majority_lower_bound`, `theorem_28_majority_asymptotic` | `Majority.lean` | Explicit constant $1/123$ for all $n \ge 2, k \ge 1$ |
| Theorem 2 | L50 | `theorem_2_main_majority_lower_bound`, `theorem_2_main_asymptotic` | `Majority.lean` | Explicit constant $\frac{1}{123}\min(1,\epsilon)$ for all $\epsilon > 0, k \le n^{1-\epsilon}$ |
| Sec. 1.2.1 & Theorem 3 | L58, L63 | `compositionComplexity_le_of_decisionBranchingProgram`, `theorem_3_bounded_width_branching_program_majority` | `BranchingProgram.lean`, `Majority.lean` | Holds for arbitrary (non-oblivious) bounded-width `PaperLib.DecisionBranchingProgram` |

## Formalization Notes

- **Explicit universal constants**: Every asymptotic $2^{-O(q)}$ and $\Omega(\cdot)$ bound is formalized with explicit positive constants valid for all $n \ge 2$ and $k \ge 1$ (`C_0 = 16` in Lemma 26, `C = 17` in Corollary 27, $1/54$ in Theorem 24, $1/123$ in Theorem 28, and $\frac{1}{123}\min(1,\epsilon)$ in Theorem 2), together with existential asymptotic corollaries.
- **Branching program reduction (Section 1.2.1 & Theorem 3)**: In a general (non-oblivious) layered branching program of width at most $W$, a segment of length $\ell$ can query up to $W \ell$ distinct input variables across all vertices in its layers. Partitioning into segments of length $\ell = \lfloor k / W \rfloor$ guarantees that every segment transition bit is $k$-local and yields $\mathrm{CC}_k(P.\mathrm{eval}) \le \lceil L / \lfloor k / W \rfloor \rceil \cdot W \cdot \lceil \log_2 W \rceil = O_W(L/k + 1)$, proving Theorem 3 for arbitrary non-oblivious bounded-width `PaperLib.DecisionBranchingProgram`s without restricting to oblivious programs.
- **Buffer-set threshold (Section 4.2, proof of Theorem 28)**: When `q = k = 1`, the paper's threshold $2^{2Cq+1} q k \le n/2$ does not by itself imply $2 \cdot 2^{2Cq+1} + 1 \le n/2$; tightening the threshold in the case split to $16 \cdot 2^{2Cq} q k \le n'$ preserves the $q = \Omega(\log(n/k))$ fallback while ensuring $|I'| \le n'/2$ and $n_{\mathrm{free}} \ge 8 \cdot 2^{2Cq}$ uniformly for all $q, k \ge 1$.
