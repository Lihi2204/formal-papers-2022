# Formalization of *A Note on Möbius Functions of Upho Posets* (`arXiv:2202.12103v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sam Hopkins, *"A Note on Möbius Functions of Upho Posets"*, `arXiv:2202.12103v3`.

## Source & Attribution

- **Title**: *A Note on Möbius Functions of Upho Posets*
- **Author(s)**: Sam Hopkins
- **Copyright**: Copyright © 2022 Sam Hopkins (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.12103v3 (`arXiv:2202.12103v3`); DOI: https://doi.org/10.37236/11084; *Electronic Journal of Combinatorics*, Volume 29, Issue 2 (2022), P2.39
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The formalization covers Theorem 1, Corollaries 1–2, Examples 1–5, all proofs, and Remarks 1, 3, and 4 of `upho_moebius.tex` (Remark 2, which reports a result of Gao, Guo, Seetharaman, and Seidel, *Discrete Math.* 345(1), 112629, 2022, and a private communication of Y. Gao on planar upho posets and "root-bifurcated" elements, together with Example 6 on dual braid monoids and noncrossing partition lattices, are external literature context outside the scope of this formalization):

1. **Foundations and Upho Posets (`Defs.lean`)**:
   - Finite-type $\mathbb{N}$-graded posets (`IsFiniteTypeGraded`), finite level sets (`rankLevelFinset`), and local finiteness of closed and lower intervals, re-exported from `PaperLib.Combinatorics.Enumerative.IsFiniteTypeGraded.Basic`.
   - Upper homogeneous posets (`IsUpho`: every principal order filter $V_p = \{q \in P : q \ge p\}$ satisfies $V_p \simeq P$), existence and uniqueness of a minimum element $\hat{0}$ in nonempty upho posets, infinitude of nontrivial upho posets, and grade-shift invariance $\rho(q) = \rho(p) + \rho(e(q))$ along principal-filter order isomorphisms.
   - Rank generating function $F_P(x) \in R\llbracket X \rrbracket$ (`rankGenFun`), characteristic generating function $\chi_P(x) \in R\llbracket X \rrbracket$ (`charGenFun`), and finite characteristic polynomial (`charPoly`), together with order-isomorphism invariance and ring-homomorphism functoriality.

2. **Main Multiplicative Inverse Theorem (`MainTheorem.lean`)**:
   - Strict-chain power equation (Equation (1)): `coeff_rankGenFun_sub_one_pow`, showing $[x^i](F_P(x) - 1)^m$ counts strict chains $\hat{0} = p_0 < p_1 < \cdots < p_m$ of end-rank $\rho(p_m) = i$.
   - Theorem 1: `charGenFun_mul_rankGenFun`, `rankGenFun_mul_charGenFun`, `charGenFun_eq_invOfUnit_rankGenFun`, and `charGenFun_eq_inv_rankGenFun`, proving $\chi_P(x) = F_P(x)^{-1}$ via Philip Hall's theorem.
   - Remark 1: `trunc_charGenFun_mul_rankGenFun_eq_one` and `charGenFun_mul_rankGenFun_of_moebius_inversion`, formalizing the alternative proof via polynomial truncations and formal-power-series limits in the product topology.

3. **Products, Meet-Semilattices, Atom-Join Subposets, and Meet Generating Functions (`Product.lean`, `MeetSemilattice.lean`)**:
   - Coordinate-sum $\mathbb{N}$-grading, preservation of `IsUpho` and `IsFiniteTypeGraded`, and multiplicativity of $F_P(x)$ and $\chi_P(x)$ on binary products `P × Q` and finite powers `Fin n → P`.
   - Corollary 1: finite atom-join subposet `atomJoinSubposet P`, Rota cross-cut vanishing `mu_eq_zero_of_notMem_atomJoinSubposet` when $P$ is a meet-semilattice, polynomiality $\chi_P(x) = \chi_{P'}(x)$ (`charGenFun_eq_charPoly_atomJoinSubposet`), and rationality $F_P(x) = \chi_{P'}(x)^{-1}$ (`rankGenFun_eq_invOfUnit_charPoly_atomJoinSubposet`, `rankGenFun_eq_inv_charPoly_atomJoinSubposet`).
   - Corollary 2: `meetBotGenFun_eq_pow_mul_subst_charGenFun`, `meetBotGenFun_eq_pow_mul_invOfUnit_subst`, and `meetBotGenFun_eq_pow_mul_inv_subst`, proving
     $$\sum_{\substack{(p_1,\ldots,p_m)\in P^m \\ p_1 \wedge \cdots \wedge p_m = \hat{0}}} x^{\rho(p_1)+\cdots+\rho(p_m)} = F_P(x)^m \cdot F_P(x^m)^{-1}$$
     for any upho meet-semilattice $P$ and $m \ge 1$.
   - Coefficient nonnegativity criteria (following Question 1 and Corollary 2): `nonneg_coeff_invOfUnit_charPoly_of_upho_extension` and `nonneg_coeff_pow_mul_subst_charPoly_of_upho_meet_extension` for extending a finite graded poset $P'$ to an upho meet-semilattice $P$.

4. **Examples 1–5 and Finite Lattice Counterparts (`ExamplesBasic.lean`, `SubspaceLattice.lean`, `ExampleSubgroup.lean`, `PartitionLattice.lean`, `ExamplePartition.lean`)**:
   - **Example 1 (`ExamplesBasic.lean`)**: grid $\mathbb{N}^n$ (`Fin n → ℕ`), lattice and upho structure, $F_{\mathbb{N}^n}(x) = (1 - x)^{-n}$, $\chi_{\mathbb{N}^n}(x) = (1 - x)^n$, order isomorphism `finsetFinOrderIsoAtomJoinGrid` between the rank-$n$ Boolean lattice `Finset (Fin n)` and `atomJoinSubposet (Fin n → ℕ)`, and $\chi_{B_n}(x) = (1 - x)^n$.
   - **Example 2 (`ExamplesBasic.lean`)**: infinite rooted $n$-ary tree (`NAryTreePoset n`), upper homogeneity, meet-semilattice structure via longest common prefix, non-lattice proof for $n \ge 2$, $F_P(x) = (1 - n x)^{-1}$, $\chi_P(x) = 1 - n x$, claw poset `ClawPoset n`, and `clawPosetOrderIsoAtomJoinTree`.
   - **Example 3 (`ExamplesBasic.lean`)**: generalized bowtie poset (`BowtiePoset n`), upper homogeneity, non-meet-semilattice proof for $n \ge 2$ (including $n = 2$), $F_P(x) = \frac{1 + (n - 1) x}{1 - x}$, and $\chi_P(x) = \frac{1 - x}{1 + (n - 1) x}$.
   - **Example 4 (`SubspaceLattice.lean`, `ExampleSubgroup.lean`)**: subgroups of $\mathbb{Z}^n$ of index a power of a prime $p$ ordered by reverse inclusion (`PrimePowerIndexSubgroup n p`), lattice structure, upper homogeneity, Hermite normal form enumeration (`card_rankLevelFinset_primePowerIndexSubgroup_eq_card_hnf`) yielding $F_P(x) = \prod_{j=0}^{n-1} (1 - p^j x)^{-1}$ and $\chi_P(x) = \prod_{j=0}^{n-1} (1 - p^j x)$, Dual Weisner Möbius evaluation and characteristic polynomial of `Submodule (ZMod p) (Fin n → ZMod p)`, and explicit order isomorphism `submoduleZModOrderIsoAtomJoinPrimeSubgroup`.
   - **Example 5 (`PartitionLattice.lean`, `ExamplePartition.lean`)**: set partition lattice $\Pi_n$ (`Finpartition univ` on `Fin n`) with Stirling second-kind rank counts $S(n, k)$ and signed Stirling first-kind characteristic coefficients $s(n, k)$; poset `NBlockPartitionPoset n` of $n$-block partitions of $\{1, \ldots, k\}$ ($k \ge n$), upper homogeneity, lattice structure, $F_P(x) = \sum_{k \ge n} S(k, n) x^{k-n} = \prod_{j=1}^n (1 - j x)^{-1}$, $\chi_P(x) = \prod_{j=1}^n (1 - j x) = \chi_{\Pi_{n+1}}(x)$, and explicit order isomorphism `finpartitionSuccOrderIsoAtomJoinNBlock`.

5. **Non-Uniqueness of Extensions and Uniform Graded Posets (`Remarks.lean`)**:
   - **Remark 3**: inclusion-ordered lattice `BoundedMaxSubsetPoset n` of finite subsets $A \subseteq \{1, 2, \ldots\}$ with $\max(A) < \#A + n$, upper homogeneity, order isomorphism of its atom-join subposet with `Finset (Fin n)`, and non-isomorphism with $\mathbb{N}^n$ for all $n \ge 2$ (`exists_nonisomorphic_upho_lattices_same_atomJoinSubposet`).
   - **Remark 4**: uniform finite bounded $\mathbb{N}$-graded posets (`IsUniformGradedPoset`, `IsUniformFilterFamily`), Dowling's Whitney matrix inverse theorem (`whitneyFirstMatrix_mul_whitneySecondMatrix`, `whitneySecondMatrix_mul_whitneyFirstMatrix`), uniformity of Boolean, subspace, and partition lattices, and mutual inversion of the $n \times n$ Stirling matrices (`stirlingFirstMatrix_mul_stirlingSecondMatrix`, `stirlingSecondMatrix_mul_stirlingFirstMatrix`).
   - **Out-of-scope literature remarks**: Remark 2 (citing Gao, Guo, Seetharaman, and Seidel, *Discrete Math.* 345(1), 112629, 2022, and a private communication of Y. Gao on planar upho posets) and Example 6 (a private communication of V. Reiner on dual braid monoids and noncrossing partition lattices) are external literature context not used in any proof in this paper and are outside the scope of this formalization.

## Formalization Notes

None.

## Module Layout

| File | Description |
| :--- | :--- |
| `Papers/arxiv_2202_12103.lean` | Umbrella module re-exporting all formalization modules |
| `Papers/arxiv_2202_12103/Defs.lean` | Re-exports `IsFiniteTypeGraded`, `IsUpho`, `rankGenFun`, `charGenFun`, `charPoly` |
| `Papers/arxiv_2202_12103/MainTheorem.lean` | Chain power identity (Equation (1)), Theorem 1 ($\chi_P(x) = F_P(x)^{-1}$), Remark 1 Möbius-inversion proof |
| `Papers/arxiv_2202_12103/Product.lean` | Binary and finite-indexed products of graded and upho posets |
| `Papers/arxiv_2202_12103/MeetSemilattice.lean` | Corollary 1 atom-join subposet & cross-cut vanishing, Corollary 2 meet generating function, positivity obstructions |
| `Papers/arxiv_2202_12103/SubspaceLattice.lean` | Subspace lattice grading, $q$-binomial counts, Dual Weisner Möbius function, characteristic polynomial |
| `Papers/arxiv_2202_12103/PartitionLattice.lean` | Partition lattice $\Pi_n$, Stirling rank counts and characteristic polynomial |
| `Papers/arxiv_2202_12103/ExamplesBasic.lean` | Example 1 (grid & Boolean lattice), Example 2 ($n$-ary tree & claw), Example 3 (bowtie) |
| `Papers/arxiv_2202_12103/ExampleSubgroup.lean` | Example 4 (prime-power-index subgroups of $\mathbb{Z}^n$ via Hermite normal form) |
| `Papers/arxiv_2202_12103/ExamplePartition.lean` | Example 5 ($n$-block partitions extending $\Pi_{n+1}$) |
| `Papers/arxiv_2202_12103/Remarks.lean` | Remark 3 (`BoundedMaxSubsetPoset n` non-uniqueness) and Remark 4 (uniform posets & Whitney/Stirling matrix inversion) |
