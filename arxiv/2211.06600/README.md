# Right Regular Triples of Semigroups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Csaba Tóth**, *"Right regular triples of semigroups"*, `arXiv:2211.06600v1` (2022).

## Scope & Verification Summary

Every formalizable definition, preliminary theorem, remark, proposition, theorem, and corollary in `arXiv:2211.06600v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero conditional conjecture hypotheses. Following Section 2 of the paper, semigroups in the paper-level statements carry `Nonempty` where mathematically required; where the index carrier $B$ in $\mathcal{M}(A; B; P)$ is used purely as an index set without invoking its multiplication, the Lean statements generalize directly to arbitrary (nonempty) index types $B$.

## Source & Attribution

- **Title**: Right regular triples of semigroups
- **Author**: Csaba Tóth (Department of Algebra, Institute of Mathematics, Budapest University of Technology and Economics)
- **Copyright**: Copyright © 2022 Csaba Tóth, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2211.06600 (formalized version: `arXiv:2211.06600v1`, submitted 2022-11-12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original source preprint is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2211_06600.lean` and `Papers/arxiv_2211_06600/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint by translating and proving its mathematical definitions, propositions, theorems, remarks, and corollaries in Lean 4. No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Overview

For a semigroup $S$, an index set $\Lambda$, and a sandwich map $P : \Lambda \to S$, let $\mathcal{M}(S; \Lambda; P)$ denote the $|I| = 1$ Rees $I \times \Lambda$ matrix semigroup without zero with multiplication $(s, \lambda)(t, \mu) = (s P(\lambda) t, \mu)$, and let $\theta_S$ denote the kernel congruence of the right regular representation $a \mapsto (x \mapsto x a)$ of $S$:

$$(a, b) \in \theta_S \iff \forall x \in S,\; x a = x b.$$

A triple $(A, B, C)$ of semigroups is *right regular with respect to* $(P, P')$ ($P : B \to A$, $P' : B \to C$) if $\mathcal{M}(A; B; P) / \theta_{\mathcal{M}(A; B; P)} \cong \mathcal{M}(C; B; P')$, and *right regular* if such maps $(P, P')$ exist.

1. **Transfer of algebraic properties from $A$ to $C$**: Along a right regular triple $(A, B, C)$, right simplicity, right-group structure, and two-sided simplicity transfer unconditionally from $A$ to $C$; left equalizer simplicity of $A$ implies left cancellativity of $C$ whenever $P' : B \to C$ is surjective or $C$ is left commutative; and left reductivity transfers from $A$ to $C$ whenever $P : B \to A$ is surjective.
2. **Sandwich congruences, medial semigroups, direct products, and retract ideals**: For $P : B \to A$, the relation $\alpha_P = \{(a_1, a_2) \mid \forall a \in A,\,\forall b \in B,\; a P(b) a_1 = a P(b) a_2\}$ is a right congruence on $A$ containing the right colon congruence $\theta_A^*$ (with equality when $P$ is surjective). Whenever $\alpha_P$ is a two-sided congruence on $A$ (in particular, whenever $A$ is medial or $P$ is surjective), $(A, B, A / \alpha_P)$ is right regular. Likewise, when $\alpha_\varphi$ is a congruence on $B$ for $\varphi : A \to B$, $(A \times B, A, A / \theta_A^* \times B / \alpha_\varphi)$ is right regular, yielding concrete families for surjective maps, retract ideals, and group ideals $B \subseteq A$ via the retraction $\varphi_B(a) = a e$.

## Module & Source Correspondence

| Paper section & item (`arXiv:2211.06600v1`) | Lean module | Key Lean declaration(s) |
|:--- |:--- |:--- |
| §1 Introduction: Nagy–Tóth quotient-chain criterion & non-isomorphism witness | `Papers.arxiv_2211_06600.StructuralTransfer`, `Papers.arxiv_2211_06600.CongruenceConstructions` | `Papers.arxiv_2211_06600.IsRightRegularTriple`, `Papers.arxiv_2211_06600.isRightRegularTriple_of_quotient_rightRegCon_mulEquiv`, `Papers.arxiv_2211_06600.exists_nontrivial_isRightRegularTriple_not_quotient_mulEquiv` |
| §2 Preliminaries: one-sided/two-sided ideals, simplicity, right groups (Clifford–Preston Thm. 1.27 & Lem. 2.2), left equalizer simple semigroups (Nagy Thm. 2.1), right regular & colon congruences, retract ideals, Rees matrix semigroups | `PaperLib.GroupTheory.Semigroup.ReesMatrix` | `Semigroup.IsLeftSimple`, `Semigroup.IsRightSimple`, `Semigroup.isSimple_iff_forall_exists_mul_mul`, `Semigroup.IsRightGroup`, `Semigroup.isRightGroup_iff_exists_mulEquiv_prod`, `Semigroup.rightRegCon`, `Con.rightColon`, `Semigroup.IsLeftEqualizerSimple`, `Semigroup.isLeftEqualizerSimple_iff_isLeftCancelMul_quotient`, `Semigroup.TwoSidedIdeal`, `Semigroup.IsRetractHom`, `Semigroup.ReesMatrix`, `Semigroup.ReesColMatrix` |
| §3 Theorem 1 (`proprightsimple`), Theorem 2 (`proprightgroup`), Theorem 3 (`propsimple`) | `Papers.arxiv_2211_06600.StructuralTransfer` | `Papers.arxiv_2211_06600.IsRightRegularTriple.isRightSimple`, `Papers.arxiv_2211_06600.IsRightRegularTriple.isRightGroup`, `Papers.arxiv_2211_06600.IsRightRegularTriple.isSimple` |
| §3 Proposition 1 (`lefteq`), Theorem 4 (`leftcanc1`), Theorem 5 (`leftcanc2`), Theorem 6 (left reductivity) | `Papers.arxiv_2211_06600.StructuralTransfer` | `Papers.arxiv_2211_06600.isLeftEqualizerSimple_reesColMatrix`, `Papers.arxiv_2211_06600.IsRightRegularTripleWith.isLeftCancelMul_of_surjective_right`, `Papers.arxiv_2211_06600.IsRightRegularTriple.isLeftCancelMul_of_isLeftCommutative`, `Papers.arxiv_2211_06600.IsRightRegularTripleWith.isLeftReductive_of_surjective_left` |
| §3 Relation $\alpha_P$, Remark 1, Theorem 7 (`Th1`), Medial Corollary 1 | `Papers.arxiv_2211_06600.CongruenceConstructions` | `Papers.arxiv_2211_06600.reesSandwichRel`, `Papers.arxiv_2211_06600.reesSandwichRel_mul_right`, `Papers.arxiv_2211_06600.isRightRegularTripleWith_self_of_reesSandwichRel_eq`, `Papers.arxiv_2211_06600.isRightRegularTripleWith_quotient_reesSandwichRel`, `Papers.arxiv_2211_06600.isRightRegularTripleWith_quotient_of_isMedial` |
| §3 Remark 2 (`Psurjective`), Corollary 2 (surjective ideal hom), Corollary 3 ($A \times B \to A$) | `Papers.arxiv_2211_06600.CongruenceConstructions` | `Papers.arxiv_2211_06600.rightColon_rightRegCon_le_reesSandwichRel`, `Papers.arxiv_2211_06600.reesSandwichRel_eq_rightColon_rightRegCon_of_surjective`, `Papers.arxiv_2211_06600.isRightRegularTripleWith_twoSidedIdeal_of_surjective`, `Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_fst` |
| §3 Theorem 8 (`thmvarphi`), Corollary 4 (surjective $\varphi$), Corollary 5 (retract ideal), group-ideal retraction & Corollary 6 (group ideal) | `Papers.arxiv_2211_06600.CongruenceConstructions` | `Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_quotient`, `Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_of_surjective`, `Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_of_isRetractHom`, `Papers.arxiv_2211_06600.isRetractHom_groupIdealRetractHom_of_isSubgroupSet`, `Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_of_isSubgroupSet_twoSidedIdeal` |
