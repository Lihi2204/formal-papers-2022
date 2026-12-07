# Formalization of `arXiv:2202.13451`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, standard Lean axioms Lean 4 (`v4.36.0`, `module` system) formalization of:

> Mario Jardón Santos, *A note on infinite partitions of free products of Boolean algebras*,
> `arXiv:2202.13451` (`main.tex`).

## Formalization Notes

Source: `main.tex` (Mario Jardón Santos, *A note on infinite
partitions of free products of Boolean algebras*).

Per the Formalization notes, each repair hypothesis added to a source definition or
statement is accompanied by (1) the exact source location, (2) the mathematical counterexample,
(3) compiling Lean refutations satisfying all remaining original hypotheses, and (4) the repaired
canonical definition and downstream theorems.

---

### Note 1: Missing `x ≠ 0` Guard in Homogeneous Boolean Algebras

1. **Source location**: `main.tex`, lines 64–66 (Definition of
   *homogeneous* Boolean algebra):
   > "A Boolean algebra $(A,+,\cdot,-,1,0)$ will be called homogeneous if for all $x \in A$, the
   > Boolean algebra defined on $A \upharpoonright x := \{y \in A : y \le x\}$ ... is isomorphic
   > to $A$."

2. **Mathematical counterexample**: Quantifying over *all* $x \in A$ includes $x = 0$ ($\bot$).
   The principal interval $A \upharpoonright 0 = \{0\}$ is a one-element Boolean algebra
   (`Subsingleton (Set.Iic (⊥ : B))`). Since every nontrivial Boolean algebra satisfies
   $\bot \neq \top$ (`Nontrivial B`), $A \upharpoonright 0$ can never be isomorphic to any
   nontrivial Boolean algebra $A$—including $\mathcal{P}(\omega)/\mathrm{fin}$, which line 68 of the
   source text immediately cites as the canonical example of a homogeneous Boolean algebra.

3. **Compiling Lean disproof (`Papers/arxiv-2202.13451/Preliminaries.lean`)**:
   - `BooleanAlgebra.IsHomogeneousUnguarded` defines the literal unguarded predicate
     `∀ x : B, Nonempty (Set.Iic x ≃o B)`.
   - `BooleanAlgebra.not_isHomogeneousUnguarded_of_nontrivial` proves
     `[Nontrivial B] → ¬ IsHomogeneousUnguarded B`.
   - `BooleanAlgebra.not_isHomogeneousUnguarded_pomegaFin` proves
     `¬ IsHomogeneousUnguarded (Order.Ideal.finiteIdeal ℕ).BooleanQuotient`.

4. **Amended formalization**:
   - `BooleanAlgebra.IsHomogeneous` in `PaperLib/Order/BooleanAlgebra/Homogeneous.lean` includes
     the standard nonzero guard `∀ ⦃a : B⦄, a ≠ ⊥ → Nonempty (Set.Iic a ≃o B)`.
   - `BooleanAlgebra.isHomogeneous_pomegaFin` in `PaperLib/SetTheory/Cardinal/ContinuumInvariants.lean`
     proves that $\mathcal{P}(\omega)/\mathrm{fin}$ satisfies the amended definition.
   - `BooleanAlgebra.jardon_splitting_partitionNumber_freeProduct_lower_bound` in
     `Papers/arxiv-2202.13451/SplittingBound.lean` proves Jardón's splitting lower bound under the
     repaired `[IsHomogeneous A] [IsHomogeneous B]` assumptions.

---

### Note 2: Missing `ℬ ≠ ∅` Guard in Rothberger Gaps

1. **Source location**: `main.tex`, lines 75–77 (Definition of
   *Rothberger gap* and $\mathfrak{b}(A)$):
   > "Let $A$ be an infinite Boolean algebra. A pair $(\mathcal{A}, \mathcal{B})$, for
   > $\mathcal{A}, \mathcal{B} \subseteq A^+$, will be called a Rothberger gap if
   > $|\mathcal{A}| = \omega$, $a \cdot b = 0$, for all $a \in \mathcal{A}$ and $b \in \mathcal{B}$,
   > and there is no $c \in A^+$ such that $a \cdot c = 0$, for all $a \in \mathcal{A}$ and
   > $b \le c$, for all $b \in \mathcal{B}$. If there exists a Rothberger gap in $A$, then define
   > $\mathfrak{b}(A):= \min\{|\mathcal{B}|: \exists \mathcal{A} \subseteq A^+\,
   > (\mathcal{A}, \mathcal{B}) \text{ is a Rothberger gap}\}$."

2. **Mathematical counterexample**: Without requiring $\mathcal{B} \neq \emptyset$, let $A$ be any
   infinite Boolean algebra, choose a countably infinite subset $S \subseteq A^+$, and set
   $\mathcal{A} := S \cup \{1\}$ and $\mathcal{B} := \emptyset$. Then $\mathcal{A}, \mathcal{B}
   \subseteq A^+$, $|\mathcal{A}| = \omega$, disjointness for all $b \in \emptyset$ holds
   vacuously, and any $c \in A^+$ disjoint from all $a \in \mathcal{A}$ satisfies $1 \cdot c = 0$,
   so $c = 0$, contradiction. Thus $(\mathcal{A}, \emptyset)$ satisfies every literal clause of
   lines 75–77 in *every* infinite Boolean algebra, collapsing the unguarded invariant
   $\mathfrak{b}_{\mathrm{unguarded}}(A)$ to $|\emptyset| = 0$ and falsifying both
   $\mathfrak{b}(P(\omega)/\mathrm{fin}) = \mathfrak{b} \ge \aleph_1$ (lines 79 and 181) and the
   nonemptiness of $E$ implicitly needed when calling $\kappa < \mathfrak{b}(B)$ in line 163.

3. **Compiling Lean disproof (`Papers/arxiv-2202.13451/Preliminaries.lean`)**:
   - `BooleanAlgebra.IsRothbergerGapUnguarded` and `BooleanAlgebra.rothbergerGapNumberUnguarded`
     formalize the literal unguarded definition.
   - `BooleanAlgebra.exists_isRothbergerGapUnguarded_empty_right` constructs `(𝒜, ∅)` satisfying
     `IsRothbergerGapUnguarded 𝒜 ∅` in every infinite Boolean algebra `B`.
   - `BooleanAlgebra.rothbergerGapNumberUnguarded_eq_zero` proves `rothbergerGapNumberUnguarded B = 0`
     for every `[Infinite B]`.
   - `BooleanAlgebra.rothbergerGapNumberUnguarded_pomegaFin_ne_boundingNumber` proves
     `rothbergerGapNumberUnguarded (Order.Ideal.finiteIdeal ℕ).BooleanQuotient ≠
       Cardinal.boundingNumber`.

4. **Amended formalization**:
   - `BooleanAlgebra.IsRothbergerGap` in `PaperLib/Order/BooleanAlgebra/CardinalInvariants.lean`
     requires `ℬ.Nonempty`, verified against `∅` by `BooleanAlgebra.not_isRothbergerGap_empty_right`
     in `Papers/arxiv-2202.13451/Preliminaries.lean`.
   - `BooleanAlgebra.rothbergerGapNumber_pomegaFin_eq` in
     `PaperLib/SetTheory/Cardinal/ContinuumInvariants.lean` proves
     `rothbergerGapNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient = Cardinal.boundingNumber`.
   - `BooleanAlgebra.isRothbergerGap_of_isPartition_sdiff` (`Preliminaries.lean`) proves `(P \ 𝒜).Nonempty`
     from `ℵ₁ ≤ partitionNumber B`, and `BooleanAlgebra.jardon_rothbergerGap_partitionNumber_freeProduct_lower_bound`
     (`RothbergerBound.lean`) splits the cases `(b '' E).Nonempty` (Rothberger-gap separation) and
     `¬ (b '' E).Nonempty` (testing `𝒜` directly).

---

### Textual Notes (No Hypothesis Changes Required)

- **Disjoint family quantifier (`main.tex` line 37)**: the text writes "$a \cdot b = 0$, for all
  $a, b \in A$", intending distinct elements $a \neq b \in P$; formalized canonically via
  `P.Pairwise Disjoint` in `BooleanAlgebra.IsDisjointFamily`.
- **Recursive index typos in the proof of Lemma 2.3 (`main.tex` lines 143–151)**:
  the informal proof swaps index letters (`n_0` for `k_0`, `k` for `n`, and `H_k^i` / `H_{k-1}` for
  `H_n^i` / `H_{n-1}`). The formalized proof of
  `Papers.arxiv_2202_13451.BooleanAlgebra.exists_countable_centered_of_indexed_rect_partition` in
  `Papers/arxiv_2202_13451/RothbergerBound.lean` implements the intended recursive choice directly.
- **Boundary at $n \in \{0, 1\}$ in Definition 2.5 (`main.tex` line 189)**: `Set.IsNAdFamily`,
  `Set.IsMaximalNAdFamily`, and `Cardinal.nMadNumber` in `Papers/arxiv_2202_13451/NMadFamilies.lean`
  are totalized cleanly for all `n : ℕ` (with `n = 0` empty/zero via
  `Set.not_isMaximalNAdFamily_zero` and `Cardinal.nMadNumber_zero_eq_zero`, and `n = 1` matching
  `Cardinal.almostDisjointnessNumber` via `Cardinal.nMadNumber_one_eq_almostDisjointnessNumber`),
  while all statements corresponding to lines 189–216 carry explicit `1 ≤ n` or `2 ≤ n` hypotheses.

## Source & Attribution

- **Title**: *A note on infinite partitions of free products of Boolean algebras*
- **Author(s)**: Mario Jardón Santos
- **Copyright**: Copyright © 2022 Mario Jardón Santos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.13451 (`arXiv:2202.13451v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

All paper declarations live in `namespace Papers.arxiv_2202_13451`.

| File | Scope | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2202_13451.lean](Papers/arxiv_2202_13451/) | Umbrella `module` export | Publicly re-exports all 4 paper submodules |
| [Preliminaries.lean](Papers/arxiv_2202_13451/Preliminaries.lean) | Section 1 preliminaries, formalization notes disproofs, Section 1 domain witness | `BooleanAlgebra.isCenteredFamily_compl_of_isPartition`, `BooleanAlgebra.exists_unique_freeProduct`, `BooleanAlgebra.not_exists_isFreeProduct_punit_bool`, `BooleanAlgebra.isPartition_inlHom_image`, `BooleanAlgebra.isPartition_inrHom_image`, `BooleanAlgebra.partitionNumber_freeProduct_le_of_isPartition`, `BooleanAlgebra.isRothbergerGap_of_isPartition_sdiff`, `BooleanAlgebra.not_isHomogeneousUnguarded_of_nontrivial`, `BooleanAlgebra.rothbergerGapNumberUnguarded_eq_zero`, `BooleanAlgebra.pomegaFin_preliminaries_witness` |
| [SplittingBound.lean](Papers/arxiv_2202_13451/SplittingBound.lean) | Rectangle normal forms & Jardón's splitting lower bound (Theorem 2.1) | `BooleanAlgebra.FreeProduct.exists_fin_disjoint_left_or_right_rect_eq`, `BooleanAlgebra.FreeProduct.exists_indexed_rect_partition_of_isPartition`, `BooleanAlgebra.splitting_lower_bound_claim`, `BooleanAlgebra.jardon_splitting_partitionNumber_freeProduct_lower_bound`, `BooleanAlgebra.pseudointersectionNumber_le_splittingNumber_of_isHomogeneous`, `BooleanAlgebra.jardon_pseudointersection_lower_bound_le_splitting_lower_bound`, `BooleanAlgebra.pomegaFin_freeProduct_splitting_bound_witness` |
| [RothbergerBound.lean](Papers/arxiv_2202_13451/RothbergerBound.lean) | Countable centered sequence (Lemma 2.3) & Rothberger-gap bound (Theorem 2.4) | `BooleanAlgebra.exists_countable_centered_of_indexed_rect_partition`, `BooleanAlgebra.jardon_rothbergerGap_partitionNumber_freeProduct_lower_bound`, `BooleanAlgebra.pomegaFin_freeProduct_rothbergerGap_bound_witness` |
| [NMadFamilies.lean](Papers/arxiv_2202_13451/NMadFamilies.lean) | Finite free powers, $n$-mad families (Definition 2.5), Monk counterexample bounds & open questions | `BooleanAlgebra.FreePower.exists_fin_disjoint_rectPi_eq`, `BooleanAlgebra.aleph_one_le_partitionNumber_freePower_pomegaFin`, `Set.IsNAdFamily`, `Set.IsMaximalNAdFamily`, `Cardinal.nMadNumber`, `Cardinal.nMadNumber_one_eq_almostDisjointnessNumber`, `Cardinal.nMadNumber_eq_partitionNumber_freePower_pomegaFin`, `Cardinal.min_splittingNumber_nMadNumber_pred_le_nMadNumber`, `Cardinal.boundingNumber_le_nMadNumber_two`, `BooleanAlgebra.splittingNumber_and_boundingNumber_lt_of_freeProduct_pomegaFin_lt`, `Cardinal.JardonQuestionOneProp`, `Cardinal.JardonQuestionTwoProp`, `Cardinal.not_monk_and_not_ch_of_jardonQuestionOneProp`, `Cardinal.not_monk_and_not_ch_of_jardonQuestionTwoProp`, `BooleanAlgebra.pomegaFin_freePower_nmad_witness` |

## Layer 3 (`PaperLib`) Reuse

The formalization builds directly on reusable Layer 3 carriers and theorems rather than reimplementing Boolean-algebra free products or cardinal invariants locally:

- `PaperLib.Order.BooleanAlgebra.FreeProduct`: `BooleanAlgebra.IsFreeProduct`, `BooleanAlgebra.FreeProduct`, `BooleanAlgebra.FreePower`, `FreeProduct.inlHom`, `FreeProduct.inrHom`, `FreeProduct.rect`, `FreeProduct.comm`, and finite box normal forms.
- `PaperLib.Order.BooleanAlgebra.Homogeneous`: `BooleanAlgebra.IsHomogeneous`, `BooleanAlgebra.IsHomogeneous.isAtomless`, principal-interval restrictions `restrictIic`.
- `PaperLib.Order.BooleanAlgebra.CardinalInvariants`: `BooleanAlgebra.IsDisjointFamily`, `BooleanAlgebra.IsPartition`, `BooleanAlgebra.IsCenteredFamily`, `BooleanAlgebra.IsPseudointersection`, `BooleanAlgebra.HasPseudointersection`, `BooleanAlgebra.IsSplittingFamily`, `BooleanAlgebra.IsRothbergerGap`, `BooleanAlgebra.HasRothbergerGap`, `BooleanAlgebra.partitionNumber`, `BooleanAlgebra.pseudointersectionNumber`, `BooleanAlgebra.splittingNumber`, `BooleanAlgebra.rothbergerGapNumber`.
- `PaperLib.Order.BooleanAlgebra.ProductInvariants`: `BooleanAlgebra.pseudointersectionNumber_freeProduct_eq_min`, `BooleanAlgebra.partitionNumber_freeProduct_le_min`, `BooleanAlgebra.MonkFreeProductPartitionProblem`, `BooleanAlgebra.jardon_partitionNumber_freeProduct_lower_bound`, `BooleanAlgebra.monk_freeProduct_counterexample_bounds`, `BooleanAlgebra.splittingNumber_freePower_eq`.
- `PaperLib.SetTheory.Cardinal.ContinuumInvariants`: `(Order.Ideal.finiteIdeal ℕ).BooleanQuotient` ($\mathcal{P}(\omega)/\mathrm{fin}$), `Cardinal.boundingNumber`, `Cardinal.splittingNumber`, `Cardinal.almostDisjointnessNumber`, `BooleanAlgebra.isHomogeneous_pomegaFin`, and the identifications of `partitionNumber`, `splittingNumber`, `rothbergerGapNumber`, and `pseudointersectionNumber` on $\mathcal{P}(\omega)/\mathrm{fin}$.
- `PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom`: `Cardinal.ContinuumHypothesis`.

## Conditional Hypotheses

- **Monk's Problem 8**: `BooleanAlgebra.MonkFreeProductPartitionProblem` is defined as an explicit internal `Prop` predicate in `PaperLib.Order.BooleanAlgebra.ProductInvariants`; its partial lower bounds and counterexample constraints are proved unconditionally under standard Lean axioms (`splittingNumber_lt_of_partitionNumber_freePower_pomegaFin_lt`, `splittingNumber_and_boundingNumber_lt_of_freeProduct_pomegaFin_lt`).
- **Jardón's Open Consistency Questions**: The two open relative-consistency questions in `main.tex` (lines 210–216) ask for set-theoretic (ZFC) models realizing $\aleph_1 = \mathfrak{s} = \mathfrak{a}(n) < \mathfrak{a}(n - 1) = \aleph_2$ and $\aleph_1 = \mathfrak{s} = \mathfrak{b} = \mathfrak{a}(2) < \mathfrak{a} = \aleph_2$. Because relative consistency is metamathematical, these two cardinal configurations are represented as explicit `Prop` predicates `Cardinal.JardonQuestionOneProp` and `Cardinal.JardonQuestionTwoProp`, with `Cardinal.JardonQuestionTwoProp → Cardinal.JardonQuestionOneProp 2` and proofs under standard Lean axioms that either configuration refutes both `BooleanAlgebra.MonkFreeProductPartitionProblem.{0}` and `Cardinal.ContinuumHypothesis`.

## Verification Commands

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2202_13451'
```
