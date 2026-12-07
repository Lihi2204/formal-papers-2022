# On a Reformulation of the Commutator Subgroup (`arXiv:2211.00187`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On a reformulation of the commutator subgroup*
- **Author(s)**: Paul A Cummings, Brian Ortega
- **Copyright**: Copyright © 2022 Paul A Cummings, Brian Ortega (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.00187 (`arXiv:2211.00187v3`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For an arbitrary semigroup $S$ (not assumed to possess an identity or inverses), potentially empty
coefficient words are modeled canonically in $S^1 = \mathrm{WithOne}(S)$ while non-empty elements
lie in $S$:

1. **One-variable orientable equations and $\mathrm{Orientable}(S)$**
   (`PaperLib.GroupTheory.Semigroup.OrientableEquations`,
   `Papers.arxiv_2211_00187.OrientableEquations`): a simple equation $a = b t c$ over $S$ has
   non-empty $a \in S$ and $b, c \in S^1$ not both empty, and is *orientable* when $a, b, c$ admit
   factorizations into elements $x_1, \dots, x_n \in S$ paired bijectively across the equality sign
   ($n_1 + n_2 + n_3 = 2n$ and $n_1 = n_2 + n_3$). The set `orientable S` of solutions forms a
   unitary subsemigroup `orientableSubsemigroup S` of $S$.
2. **Two-variable orientable equations and $\sigma_{\mathrm{orient}}$**
   (`PaperLib.GroupTheory.Semigroup.OrientableCongruence`,
   `Papers.arxiv_2211_00187.OrientableEquations`): a two-variable simple equation
   $a t_1 b = c t_2 d$ over $S$ with $a, b, c, d \in S^1$ is *orientable* when $(a, b)$ and $(c, d)$
   factor into bijectively paired elements $x_1, \dots, x_n \in S$. Solution pairs define a
   multiplicative congruence `orientableCon S` whose quotient `(orientableCon S).Quotient` is a
   commutative, cancellative semigroup. Whenever `orientable S` is non-empty, it forms a single
   congruence class serving as the unique two-sided identity of `(orientableCon S).Quotient`; when
   $M$ is a monoid, $w \in \mathrm{Orientable}(M)$ if and only if $w$ is orientably equivalent to
   $1$. Sharpness of the non-emptiness hypothesis is demonstrated on `Multiplicative ℕ+`, where
   `orientable (Multiplicative ℕ+) = ∅` and the quotient admits no identity element, while
   non-bijective self-maps on `Fin 3` witness a non-monoid semigroup with non-empty orientable
   subset.
3. **Groups, commutator subgroups, and abelianization**
   (`Papers.arxiv_2211_00187.CommutatorSubgroup`): for any group $G$, `orientable G` coincides
   with the commutator subgroup `commutator G` ($[G, G]$) as sets, subsemigroups, and subgroups
   (`orientable_eq_commutator`, `orientableSubgroup_eq_commutator`), and `orientableCon G` coincides
   with `QuotientGroup.con (commutator G)` (`orientableCon_eq_quotientGroupCon_commutator`),
   yielding canonical multiplicative isomorphisms
   `(orientableCon G).Quotient ≃* G ⧸ commutator G` and
   `(orientableCon G).Quotient ≃* Abelianization G`. Non-abelian behavior is illustrated on
   `Equiv.Perm (Fin 3)`, where `{1} ⊂neq orientable (Equiv.Perm (Fin 3)) ⊂neq Set.univ` and the
   orientable quotient has order $2$ (`≃* ℤˣ`).

## Section-to-Module Mapping

| Paper section (`arXiv:2211.00187v3`) / Library module | Lean module | Key declarations |
| :--- | :--- | :--- |
| Reusable library: one-variable simple and orientable equations, $\mathrm{Orientable}(S)$, and unitarity | `PaperLib/GroupTheory/Semigroup/OrientableEquations.lean` | `Semigroup.withOneProd`, `Semigroup.SimpleEquation`, `Semigroup.SimpleEquation.IsSatisfiedBy`, `Semigroup.SimpleEquation.IsOrientable`, `Semigroup.IsOrientableElement`, `Semigroup.orientable`, `Semigroup.orientableSubsemigroup` |
| Reusable library: two-variable orientable equations, $\sigma_{\mathrm{orient}}$, quotient commutativity/cancellativity, identity, unitarity, and monoid characterization | `PaperLib/GroupTheory/Semigroup/OrientableCongruence.lean` | `Semigroup.TwoVarSimpleEquation`, `Semigroup.TwoVarSimpleEquation.IsSatisfiedBy`, `Semigroup.TwoVarSimpleEquation.IsOrientable`, `Semigroup.OrientablyEquivalent`, `Semigroup.orientableCon`, `Semigroup.instCommSemigroupOrientableConQuotient`, `Semigroup.instIsCancelMulOrientableConQuotient`, `Semigroup.existsUnique_identity_of_orientable_nonempty`, `Semigroup.orientableQuotientCommMonoid`, `Semigroup.mem_orientable_of_mul_left_mem`, `Semigroup.mem_orientable_of_mul_right_mem`, `Semigroup.mem_orientable_monoid_iff_orientablyEquivalent_one` |
| Canonical paper aliases for Sections 0–1 definitions | `Papers/arxiv_2211_00187/Defs.lean` | `withOneProd`, `SimpleEquation`, `SimpleEquation.IsSatisfiedBy`, `SimpleEquation.IsOrientable`, `IsOrientableElement`, `orientable`, `orientableSubsemigroup`, `TwoVarSimpleEquation`, `TwoVarSimpleEquation.IsSatisfiedBy`, `TwoVarSimpleEquation.IsOrientable`, `OrientablyEquivalent`, `orientableCon`, `orientableQuotientCommMonoidOfMem`, `orientableQuotientCommMonoid` |
| Introduction & Section 1: Orientable Equations | `Papers/arxiv_2211_00187/OrientableEquations.lean` | `one_mem_orientable`, `mem_orientable_monoid_iff_orientablyEquivalent_one`, `mem_orientable_monoid_iff_quotient_eq_one`, `orientable_mul_mem`, `mem_orientable_of_mul_left_mem`, `mem_orientable_of_mul_right_mem`, `orientableCon_quotient_mul_comm`, `orientableCon_quotient_mul_left_cancel`, `orientableCon_quotient_mul_right_cancel`, `existsUnique_identity_of_orientable_nonempty` |
| Section 2: Main Results (, , and $G / \sigma_{\mathrm{orient}} = G / [G, G]$) | `Papers/arxiv_2211_00187/CommutatorSubgroup.lean` | `commutatorElement_mem_orientable`, `mem_orientable_of_mul_commutatorElement_mem`, `orientable_eq_commutator`, `orientableSubgroup_eq_commutator`, `orientablyEquivalent_group_iff`, `orientableEquivClass_eq_commutatorClass`, `orientableCon_eq_quotientGroupCon_commutator`, `orientableQuotientMulEquivQuotientCommutator`, `orientableQuotientMulEquivAbelianization` |
| Paper root module | `Papers/arxiv_2211_00187.lean` | Re-exports `Papers.arxiv_2211_00187.Defs`, `Papers.arxiv_2211_00187.OrientableEquations`, and `Papers.arxiv_2211_00187.CommutatorSubgroup` |

## Formalization Notes

None.
