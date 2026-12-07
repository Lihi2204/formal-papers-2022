# Formalization of `arXiv:2211.12917v1`: Matching Variables to Equations in Infinite Linear Equation Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of J. Pascal Gollin and Attila Joó,
*"Matching variables to equations in infinite linear equation systems"* (`arXiv:2211.12917v1`,
staged at `Infinite_thin_linear_equation_systems.tex`).

## Formalization Notes

Lemma 3.2 requires $\mu(f) \neq +\infty$ (`BipartiteGraph.mu f ≠ ⊤`) at limit ordinals; Theorem 1
and Corollary 2 hold unconditionally with zero repair.

### Note 1 — Missing $\mu(f) \neq +\infty$ Hypothesis at Limit Ordinals in Lemma 3.2

1. **Exact source location**:
   `Infinite_thin_linear_equation_systems.tex` (`arXiv:2211.12917v1`),
   Section 3, Lemma 3.2 (lines 350–354) and its limit-ordinal proof step (line 362):
   - Statement (lines 352–353): *"If $f$ is a saturated string such that $\mu$ takes non-negative
     finite values on all proper initial segments of $f$, then for every finite
     $I_0 \subseteq \mathsf{ran}_I(f)$, there is a finite $I' \subseteq \mathsf{ran}_I(f)$ extending
     $I_0$ and a finite $J' \subseteq \mathsf{ran}_J(f)$ such that
     $\mu(f) = \lvert I' \rvert - r(A \upharpoonright (I' \times J'))$."*
   - Proof step (line 362): *"If $\alpha$ is a limit ordinal, then
     $U := \{ \beta < \alpha \,\colon\, \mu(f \upharpoonright \beta) = \mu(f) \}$ is unbounded in
     $\alpha$ by the definition of $\mu$."*

2. **Mathematical counterexample**:
   Let $I = J = \mathbb{N}$, $\mathbb{F} = \mathbb{Q}$, and $A = 1: \mathbb{N} \times \mathbb{N}
   \to \mathbb{Q}$ be the infinite identity matrix. Then $A$ is row-thin and the homogeneous thin
   system $A x = 0$ admits only the trivial solution $x = 0$. Let $\alpha = \omega$ and let
   $f : \omega \to J \sqcup I$ enumerate all bottom (equation) vertices via $f(n) = \iota_I(n)$
   ($n < \omega$). Then:
   - $f$ is injective (a string) and $G_A$-saturated (vacuously, since $\mathsf{ran}_J(f) =
     \varnothing$);
   - for every proper initial segment $n < \omega$, $\mu(f \upharpoonright n) = n \in
     \mathbb{Z}_{\ge 0}$ is non-negative and finite;
   - yet at the limit ordinal $\omega$,
     \[
       \mu(f) = \liminf_{n < \omega} \mu(f \upharpoonright n) = \liminf_{n < \omega} n = +\infty,
     \]
     so $U = \{ n < \omega \colon n = +\infty \} = \varnothing$ is empty rather than unbounded in
     $\omega$, and $\mu(f) = +\infty$ cannot equal $\lvert I' \rvert - r(A \upharpoonright (I'
     \times J')) \in \mathbb{Z}$ for any finite sets $I' \subseteq \mathsf{ran}_I(f)$ and
     $J' \subseteq \mathsf{ran}_J(f)$.

3. **Lean 4 counterexample and formalization**:
   Committed in `Papers/arxiv_2211_12917/ErrataWitness.lean`:
   - `Papers.arxiv_2211_12917.omegaBotString` and `Papers.arxiv_2211_12917.mu_omegaBotString`
   - `Papers.arxiv_2211_12917.omegaBotString_unrepaired_lemma_main_counterexample` (jointly proving
     `A.IsRowThin`, `∀ x, A.thinMulVec x = 0 → x = 0`, `Function.Injective omegaBotString`,
     `(supportBipartiteGraph A).IsSaturated omegaBotString`, non-negative finiteness of `mu` on
     every proper initial segment $\beta < \omega$, `(∅ : Finset ℕ) ⊆ botRange omegaBotString`, and
     `mu omegaBotString = ⊤`)
   - `Papers.arxiv_2211_12917.not_forall_unrepaired_lemma_main_omega0` (counterexample to the universally
     quantified unmodified Lemma 3.2 at $\alpha = \omega$).

4. **Sharp amended theorem & impact on main results**:
   Adding the single sharp hypothesis `hmu_ne_top : BipartiteGraph.mu f ≠ ⊤` ($\mu(f) \neq +\infty$)
   restores the limit-ordinal cofinal attainment step (via
   `BipartiteGraph.exists_lt_mu_restrictLe_eq_of_limit`) and yields the sharp amended theorems
   `Papers.arxiv_2211_12917.exists_finset_mu_eq_card_sub_rank` and
   `Papers.arxiv_2211_12917.exists_finite_subset_mu_eq_ncard_sub_cRank` in
   `Papers/arxiv_2211_12917/SaturatedRank.lean` (with non-vacuity at $\alpha = \omega$ verified by
   `Papers.arxiv_2211_12917.omegaAlternatingString_exists_finset_mu_eq_card_sub_rank`).
   **Zero impact on Theorem 1 or Corollary 2**: in
   the proof of Theorem 1 (lines 409–412), Lemma 3.2 is invoked exclusively on a minimal negative
   prefix $f'$ satisfying $\mu(f') < 0$, which automatically implies $\mu(f') \neq +\infty$
   (`BipartiteGraph.exists_restrictLe_mu_lt_zero_minimal`). Consequently, both Theorem 1 and
   Corollary 2 hold unconditionally with 1-to-1 binders matching the paper verbatim.

## Source & Attribution

- **Title**: *Matching variables to equations in infinite linear equation systems*
- **Author(s)**: J. Pascal Gollin, Attila Joó
- **Copyright**: Copyright © 2022 J. Pascal Gollin, Attila Joó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.12917 (`arXiv:2211.12917v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

1. **`PaperLib.LinearAlgebra.ThinSystem.Basic`** (`PaperLib/LinearAlgebra/ThinSystem/Basic.lean`):
   - Row-thin and column-thin matrices (`Matrix.IsRowThin`, `Matrix.IsColThin`), guarded thin
     matrix-vector multiplication (`Matrix.thinMulVec`, `Matrix.IsRowThin.thinMulVecLin`), thin
     families (`IsThinFamily`), thin linear combinations (`thinLinearCombination`), and thin linear
     independence (`IsThinlyIndependent`).
   - **Cowen–Emerson Compactness Theorem (Theorem 2.1)**: proved over arbitrary
     (possibly non-commutative) division rings (`Matrix.IsRowThin.exists_thinMulVec_eq_iff_forall_finset`,
     `Matrix.IsRowThin.isThinSolvable_iff_forall_finset`,
     `Matrix.IsRowThin.exists_finset_not_solvable_of_not_exists`), paired with the Bézout
     $(2^n, 3^n)$ sharpness counterexample over $\mathbb{Z}$
     (`Matrix.bezoutThinMatrix_compactness_counterexample`).
2. **`PaperLib.Combinatorics.InfiniteMatching`**
   (`PaperLib/Combinatorics/InfiniteMatching/{CantorBernstein,TransfiniteString,SingleStep,Wojciechowski}.lean`):
   - **Bipartite Cantor–Bernstein Theorem (Theorem 2.3)**:
     `BipartiteGraph.exists_isPerfectMatching_of_coversTop_coversBot` and
     `BipartiteGraph.exists_isPerfectMatching_of_covers`.
   - **Transfinite Strings and Margin $\mu_G(f) \in \overline{\mathbb{Z}}$**:
     `BipartiteGraph.IsSaturated`, `BipartiteGraph.mu`, `BipartiteGraph.IsMuAdmissible`,
     unconditional quantitative soundness `BipartiteGraph.eintCard_botRange_diff_le_mu`, limit
     attainment `BipartiteGraph.exists_lt_mu_restrictLe_eq_of_limit`, and minimal negative prefix
     extraction `BipartiteGraph.exists_restrictLe_mu_lt_zero_minimal`.
   - **Wojciechowski's Criterion (Theorem 2.2)**: proved under standard Lean axioms via
     partition/half-split gluing, Zorn's lemma on tight saturated strings, and countable
     neighbor-closure queues (`BipartiteGraph.exists_isMatching_coversTop_univ_iff_isMuAdmissible`,
     `BipartiteGraph.exists_isMatching_coversTop_univ_iff_forall_mu_nonneg`), paired with the
     uncountable bottom-degree sharpness counterexample on $K_{\mathcal{P}(\mathbb{N}), \mathbb{N}}$
     (`BipartiteGraph.completeGraph_set_nat_nat_sharpness`).
3. **`Papers.arxiv_2211_12917`** (`Papers/arxiv_2211_12917.lean`,
   `Papers/arxiv_2211_12917/{Defs,ErrataWitness,SaturatedRank,MainResults}.lean`):
   - `Defs.lean`: Section 2 upstream theorem recalls (`compact_thinLES`, `mu_nonneg_of_coversTop`,
     `wojciechowski_criterion`, `bipartite_cantor_bernstein`), the support bipartite graph
     $G_A = (J, I, E)$ (`supportBipartiteGraph`), and Observation 3.1
     (`apply_eq_zero_of_isSaturated_supportBipartiteGraph`,
     `submatrix_id_topRange_eq_zero_of_isSaturated`).
   - `ErrataWitness.lean`: compiling $\alpha = \omega$ counterexample and disproof of the
     unmodified limit step in Lemma 3.2 (`omegaBotString`,
     `omegaBotString_unrepaired_lemma_main_counterexample`,
     `not_forall_unrepaired_lemma_main_omega0`).
   - `SaturatedRank.lean`: finite submatrix rank helpers
     (`rank_submatrix_cons_row_of_forall_eq_zero`,
     `rank_submatrix_cons_col_of_not_exists_mulVec`), the sharp amended Lemma 3.2
     (`exists_finset_mu_eq_card_sub_rank` and
     `exists_finite_subset_mu_eq_ncard_sub_cRank`), and the $\alpha = \omega$ limit-ordinal
     non-vacuity witness (`omegaAlternatingString_exists_finset_mu_eq_card_sub_rank`).
   - `MainResults.lean`: Theorem 1
     (`exists_injective_apply_ne_zero_of_rowThin_of_trivial_ker`,
     `exists_injective_apply_ne_zero_of_rowThin`, and
     `exists_isMatching_coversTop_supportBipartiteGraph`), SDR characterization for thinly
     independent families (`exists_injective_mem_support_of_isThinlyIndependent`), Corollary 2
     (`exists_bijective_apply_ne_zero_of_isThinlyIndependent` and
     `exists_equiv_submatrix_diag_ne_zero_of_isThinlyIndependent`), both Section 1 sharpness
     counterexamples in $\mathrm{GF}(2)^{\mathbb{N}}$ (`not_exists_injective_of_basis_nat_zmod2` and
     `zmod2UnitOnesFamily_thin_linearIndependent_no_support_injection`), and infinite intended-domain
     joint non-vacuity witnesses (`coupledSwapMatrix_joint_witness`,
     `duplicatedRowMatrix_one_sided_witness`).
