# Constructing Well-Bounded Operators Not of Type (B) on a Class of Inductive Limits

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alan Stoneham, *Constructing Well-bounded Operators not of type (B) on a Class of Inductive Limits*, `arXiv:2208.08633v1`.

## Formalization Notes

### 1. Statement Discrepancies in Remark 3.8 (`main.tex`, lines 557–559)

In `arXiv:2208.08633v1` (Section 3.2, Remark 3.8, `main.tex:557-559`), the manuscript remarks that the projection sequence $\{Q_n\}_{n=1}^\infty$ of Lemma 3.7 (, `main.tex:511-555`) can be constructed more generally from any operator $p \in B(X_i, S_i)$ and collection $\{\alpha_m\}_{m=1}^\infty \subset F(S_i, E)$ satisfying
$$\sup_m \|\alpha_m\| < \infty, \qquad \alpha_m p \neq \alpha_m \quad (\forall m \in \mathbb{Z}^+), \qquad \alpha_m p \neq \alpha_n p \quad (\forall m \neq n).$$

Three points require refinement for the generalized construction to hold:

1. **Domain space notation**: Remark 3.8 writes $p \in B(X_i, S_i)$ instead of $p \in B(B_i, S_i)$, where $(B_i, S_i)$ is the $i$-th Pisier building block (`i : Fin 3`).
2. **Non-vanishing composites**: For each $\alpha_m p$ to belong to the finite-rank index set $A(E) = \bigsqcup_{i=1}^3 F(S_i, E)$ (where Section 2.2 requires nonzero operators), one must also require $\alpha_m \circ p|_{S_i} \neq 0$ for all $m$.
3. **Off-diagonal disjointness or idempotence of $p|_{S_i}$**: The hypotheses $\alpha_m p \neq \alpha_m$ and $\alpha_m p \neq \alpha_n p$ ($m \neq n$) do not prevent off-diagonal collisions $\alpha_m p = \alpha_k$ for $m \neq k$. When such a collision occurs, idempotence $Q_n^2 = Q_n$ and the increasing-projection identity $Q_m Q_n = Q_{\min(m,n)}$ fail, both for the summed operator `pisierGeneralBProj` and for the literal piecewise coordinate formula (`main.tex:502-506`) under either precedence convention for overlapping indices.

#### Compiling Counterexample (`Papers/arxiv_2208_08633/GeneralBProjCounterexample.lean`)

On the nontrivial complex Banach space $E = \mathbb{C}$ and building block $i = 1$ ($B_2 = L^1(\mathbb{T})$, $S_2 = H^1(\mathbb{T})$), define:
- `remark38CounterexampleP`: $p \in B(B_2, S_2)$ given by $p(f) = \hat{f}(0)\, e_1 + \hat{f}(1)\, e_2$, where $e_k(z) = z^k \in H^1(\mathbb{T})$;
- `remark38CounterexampleAlpha`: rank-$1$ functionals $\alpha_m \in F(S_2, \mathbb{C})$ given by $\alpha_0(f) = \hat{f}(1)$, $\alpha_1(f) = \hat{f}(2)$, and $\alpha_{m+2}(f) = \hat{f}(1) + 2^{-(m+2)} \hat{f}(2)$.

These satisfy every explicit condition stated in Remark 3.8:
- $\|\alpha_m\| \le 2$ for all $m$ (`remark38Counterexample_bddAbove`),
- $\alpha_m \neq \alpha_n$ for all $m \neq n$ (`remark38Counterexample_alpha_injective`),
- $\alpha_m \circ p|_{S_2} \neq 0$ for all $m$ (`remark38Counterexample_comp_ne_zero`),
- $\alpha_m \circ p|_{S_2} \neq \alpha_m$ for all $m$ (`remark38Counterexample_comp_ne_self`),
- $\alpha_m \circ p|_{S_2} \neq \alpha_n \circ p|_{S_2}$ for all $m \neq n$ (`remark38Counterexample_comp_injective`),

while colliding off-diagonally via $\alpha_1 \circ p|_{S_2} = \alpha_0$. Consequently:
- `not_isIncreasingProjSeq_remark38Counterexample` proves that `pisierGeneralBProj` fails `ContinuousLinearMap.IsIncreasingProjSeq` (already failing idempotence at stage $n = 1$);
- `not_isIncreasingProjSeq_remark38Counterexample_piecewise` proves that both branch-precedence disambiguations (`branchTwoPriority = true` and `false`) of the literal piecewise coordinate formula (`remark38PiecewiseProj`) fail `ContinuousLinearMap.IsIncreasingProjSeq`.

(Note that the counterexample uses $0$-based natural indexing matching the Lean formalization; shifting indices $m \mapsto m + 1$ recovers the $1$-based indexing of the manuscript.)

#### Adjusted formulations (`Papers/arxiv_2208_08633/StepProjections.lean`)

1. `isIncreasingProjSeq_pisierGeneralBProj`: adds the sharp conditions $\alpha_m \circ p|_{S_i} \neq 0$ (`hne`) and off-diagonal disjointness $\alpha_m \circ p|_{S_i} \neq \alpha_k$ for all $m, k$ (`hdisj`), proving both `ContinuousLinearMap.IsIncreasingProjSeq` and uniform boundedness $\|Q_n\| \le 1 + M\|p\|$.
2. `isIncreasingProjSeq_pisierGeneralBProj_of_idempotent`: assumes idempotence of $p|_{S_i}$ (`IsIdempotentElem (p.comp (pisierBlockS i).subtypeL)`) together with the manuscript's stated conditions $\alpha_m p \neq \alpha_m$, injectivity of $m \mapsto \alpha_m p$, $\sup_m \|\alpha_m\| < \infty$, and $\alpha_m p \neq 0$, showing that idempotence automatically rules out off-diagonal collisions $\alpha_m p = \alpha_k$ (matching the setting of Lemma 3.7 with `circleMeanProj`). Additionally, descending $\{Q_n\}$ to $\tilde{E}$ as in Lemma 3.9 uses $\|\alpha_m p\| = 1$ (`pisierOp_pisierGeneralBProj_eq_zero`).

## Source & Attribution

- **Title**: *Constructing Well-bounded Operators not of type (B) on a Class of Inductive Limits*
- **Author(s)**: Alan Stoneham
- **Copyright**: Copyright © 2022 Alan Stoneham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.08633 (`arXiv:2208.08633v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, remark, lemma, proposition, corollary, and theorem in Sections 1–3 of `main.tex` (`arXiv:2208.08633v1`) is formalized and proved inside `namespace Papers.arxiv_2208_08633` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom pillars.

Standard tacit hypotheses made explicit in the formal statements:
- `[Nontrivial E]` on constructions requiring the finite-rank operator index set $A(E) = \bigsqcup_{i=1}^3 F(S_i, E)$ to be nonempty (Theorem 2.8, Lemma 3.6, Lemma 3.9, Corollary 3.10, Main Theorem 3.11); on the zero space $E = \{0\}$, $A(E) = \emptyset$, so $X_{\{0\}} = \{0\}$ admits no increasing sequence of distinct projections.
- `StrictMono lam` for the strictly increasing convergent sequence $\{\lambda_n\}$ in the type (B) iff characterization (Theorem 2.3 Part 2), and `Monotone lam` in the well-boundedness part (Theorem 2.3 Part 1).
- Remark 3.8 (`main.tex:557-559`) omits off-diagonal disjointness $\alpha_m p \neq \alpha_k$ ($m \neq k$) or idempotence of $p|_{S_i}$ (along with $\alpha_m p \neq 0$ and the domain notation $B(B_i, S_i)$); see `## Formalization Notes` for details, adjusted formulations, and a compiling counterexample.

## Module Inventory

- [Papers/arxiv_2208_08633.lean](Papers/arxiv_2208_08633/): Top-level re-export module for all paper results.
- [Papers/arxiv_2208_08633/InductiveLimit.lean](Papers/arxiv_2208_08633/InductiveLimit.lean): Banach inductive limits $\mathrm{Ind}(E_n, j_n)$, shift equivalence `indShiftEquiv`, operator lifting `indLiftOp`, Kisljakov's pushout `KisljakovSpace`, quotient isometry `kisljakovQuotientEquiv`, and Lemma 2.7 (`lpOneQuotientEquiv`).
- [Papers/arxiv_2208_08633/PisierSpace.lean](Papers/arxiv_2208_08633/PisierSpace.lean): Pisier's building blocks $(B_1, S_1)$, $(B_2, S_2)$, $(B_3, S_3)$, one-step extension `PisierStep`, iterated tower `PisierIter`, inductive limit $X_E$ (`PisierInductiveLimit`), Khintchine isomorphism $S_1 \simeq_L \ell^2$, and Theorem 2.8 (non-reflexivity of $X_E$).
- [Papers/arxiv_2208_08633/ProjectionSeries.lean](Papers/arxiv_2208_08633/ProjectionSeries.lean): Projection-series operator `projSeriesOp` and Theorem 2.3 Part 1 (`isWellBounded_projSeriesOp`).
- [Papers/arxiv_2208_08633/ProjectionSeriesTypeB.lean](Papers/arxiv_2208_08633/ProjectionSeriesTypeB.lean): Theorem 2.3 Part 2 (`isWellBoundedTypeB_projSeriesOp_iff`, `isWellBoundedTypeB_projSeriesOp_iff_forall_exists_tendsto`).
- [Papers/arxiv_2208_08633/SubspaceCriteria.lean](Papers/arxiv_2208_08633/SubspaceCriteria.lean): Theorem 2.4 (`exists_wellBounded_not_typeB_of_c0_subspace`) and Theorem 2.5 (`exists_wellBounded_not_typeB_of_complemented_schauderBasis`).
- [Papers/arxiv_2208_08633/ProjectionLift.lean](Papers/arxiv_2208_08633/ProjectionLift.lean): Lemma 3.1 (`pisierStepProj`, adjoint formula `pisierBProj_dual_singleLI`), Lemma 3.2 (`pisierIndProj`), Lemma 3.3 (`exists_lift_increasingProjSeq_pisierStep`), Theorem 3.4 (`exists_lift_increasingProjSeq_pisierInd`), and Lemma 3.5 (`exists_not_tendsto_pisierStepProj`).
- [Papers/arxiv_2208_08633/StepProjections.lean](Papers/arxiv_2208_08633/StepProjections.lean): Lemma 3.6 (`exists_increasingProjSeq_pisierStep_of_finiteDimensional`), Lemma 3.7 & Remark 3.8 repairs (`pisierGeneralBProj`, `isIncreasingProjSeq_pisierGeneralBProj`, `isIncreasingProjSeq_pisierGeneralBProj_of_idempotent`, `pisierInfDimBProj`), and Lemma 3.9 (`exists_increasingProjSeq_pisierStep_of_infiniteDimensional`, `exists_increasingProjSeq_pisierStep`).
- [Papers/arxiv_2208_08633/GeneralBProjCounterexample.lean](Papers/arxiv_2208_08633/GeneralBProjCounterexample.lean): Compiling counterexample on $(B_2, S_2) = (L^1(\mathbb{T}), H^1(\mathbb{T}))$ showing that Remark 3.8 requires off-diagonal disjointness or idempotence of $p|_{S_i}$ (`not_isIncreasingProjSeq_remark38Counterexample`, `not_isIncreasingProjSeq_remark38Counterexample_piecewise`).
- [Papers/arxiv_2208_08633/PisierWellBounded.lean](Papers/arxiv_2208_08633/PisierWellBounded.lean): Shift equivalence `pisierShiftEquiv`, Corollary 3.10 (`exists_increasingProjSeq_pisierInductiveLimit`, `exists_increasingProjSeq_not_sot_pisierInductiveLimit`), Main Theorem 3.11 (`exists_wellBounded_not_typeB_pisierInductiveLimit`), and non-vacuity specializations on $\mathbb{C}$ and $\ell^2(\mathbb{N}, \mathbb{C})$.

## Reusable Upstream Dependencies

- `PaperLib/Analysis/Spectral/WellBounded.lean`: `ContinuousLinearMap.IsWellBounded`, `ContinuousLinearMap.IsSpectralFamily`, `ContinuousLinearMap.HasRiemannStieltjesIntegral`, `ContinuousLinearMap.IsWellBoundedTypeB`, `ContinuousLinearMap.IsIncreasingProjSeq`.
- `PaperLib/Analysis/BanachLocalTheory/ThreeSpaceReflexivity.lean`: Three-space property of Banach-space reflexivity and contrapositive transfers across quotients and linear isometries.
- `PaperLib/Analysis/BanachLocalTheory/Kahane.lean`: Khintchine inequalities for Rademacher series.
- `TauCeti`: `TauCeti.Analysis.Normed.Module.Bases.Reflexive`, `TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete`, `TauCeti.Analysis.Fourier.AddCircle`, `TauCeti.Analysis.LocallyConvex.StrongOperatorTopology`.
