# Interior ideal in regular and intra regular semigroup (`arXiv:2202.08484v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled text of `main.tex` (`arXiv:2202.08484v1`), and all Lean declarations live in `namespace Papers.arxiv_2202_08484`.

### 1. Non-associative multiplication table in Example 1.2

- **Compiled source**: `main.tex`, Section 1, Example 1.2 (lines 136–161).
- **Note**: The $4 \times 4$ Cayley table printed for $S = \{a, b, c, d\}$ sets $a \cdot a = a$, $a \cdot b = c$, $a \cdot c = b$, $b \cdot a = c$, $c \cdot a = b$, and all remaining products equal to $d$. This binary operation is not associative, because $(a \cdot a) \cdot b = a \cdot b = c \ne b = a \cdot c = a \cdot (a \cdot b)$.
- **Lean counterexample**: [`ex12PaperMul_not_assoc`](Papers/arxiv_2202_08484/Preliminaries.lean#L996-L998) shows that `ex12PaperMul` fails associativity.
- **Amended witness**: [`Ex12Semigroup`](Papers/arxiv_2202_08484/Preliminaries.lean#L1002-L1061) equips $\{a, b, c, d\}$ with the associative multiplication $b \cdot c = c \cdot b = a$ (all other products equal to $d$), on which $\{b, d\}$ and $\{c, d\}$ are interior ideals that are neither left nor right ideals (`Ex12Semigroup.interiorBD_not_isLeftIdeal`, `Ex12Semigroup.interiorBD_not_isRightIdeal`, `Ex12Semigroup.interiorCD_not_isLeftIdeal`, `Ex12Semigroup.interiorCD_not_isRightIdeal`).

### 2. Remark that a prime interior ideal need not be strongly prime

- **Compiled source**: `main.tex`, Section 1, remark following Definition 1.4 (line 198).
- **Note**: The text states that *"a prime interior ideal is not necessarily strongly prime."* In fact, in any semigroup $S$, every prime interior ideal is strongly prime: if $I$ is a prime (hence semiprime) interior ideal and $I_1 I_2 \cap I_2 I_1 \subseteq I$ for interior ideals $I_1, I_2$, then $(I_1 \cap I_2)^2 \subseteq I_1 I_2 \cap I_2 I_1 \subseteq I$ implies $I_1 \cap I_2 \subseteq I$, so $(S I_1 S)(S I_2 S) \subseteq I_1 \cap I_2 \subseteq I$, yielding $S I_1 S \subseteq I$ or $S I_2 S \subseteq I$; applying semiprimeness to $A^2 \cup S A S$ then gives $I_1 \subseteq I$ or $I_2 \subseteq I$.
- **Lean disproof and repaired characterization**: [`InteriorIdeal.IsPrime.isStronglyPrime`](Papers/arxiv_2202_08484/Preliminaries.lean#L1190-L1199) and [`InteriorIdeal.isPrime_iff_isStronglyPrime`](Papers/arxiv_2202_08484/Preliminaries.lean#L1202-L1203) prove that primeness and strong primeness coincide for interior ideals in every semigroup. (The companion assertion on line 199 that a semiprime interior ideal need not be prime holds on `Ex15Elem`: `Ex15Elem.idealA_isSemiprime` and `Ex15Elem.idealA_not_isPrime`.)

### 3. Reading of the converse in Theorem 1.10

- **Compiled source**: `main.tex`, Section 1, Theorem 1.10 (lines 234–238).
- **Note**: Theorem 1.10 states: *"Let $S$ be a regular semigroup. Then every bi-ideal of $S$ is a quasi-ideal, and conversely."* Inside a regular semigroup $S$, every quasi-ideal is a bi-ideal (`QuasiIdeal.toBiIdeal`, which holds in any semigroup) and every bi-ideal is a quasi-ideal (`BiIdeal.toQuasiIdealOfIsRegular`), yielding the equivalence `isBiIdealSet_iff_isQuasiIdealSet_of_isRegular`. By contrast, the outer converse (that coincidence of bi-ideals and quasi-ideals implies $S$ is regular) does not hold in general, as witnessed by the two-element null semigroup `ZeroTwoSemigroup`.

### 4. Reverse citation in Theorem 2.4 (`(2) => (3)`)

- **Compiled source**: `main.tex`, Section 2, Theorem 2.4 proof of $(2) \Rightarrow (3)$ (lines 346–347).
- **Note**: The proof justifies $(2) \Rightarrow (3)$ ("for a quasi-ideal $Q$ and an ideal $J$, $Q \cap J = Q J Q$" implies "for a quasi-ideal $Q$ and an interior ideal $I$, $Q \cap I = Q I Q$") by citing Lemma 1.1, which states that every two-sided ideal is an interior ideal. That implication runs in the reversed direction, because an arbitrary interior ideal need not be a two-sided ideal (`Ex12Semigroup.interiorBD_not_isLeftIdeal` in [`Preliminaries.lean`](Papers/arxiv_2202_08484/Preliminaries.lean#L1034-L1038)).
- **Amended proof**: The statement of Theorem 2.4 holds in full; $(2) \Rightarrow (3)$ follows by first proving $(2) \Rightarrow (1)$ (taking $J = S$) and then $(1) \Rightarrow (3)$ (implemented in [`isRegular_tfae_quasi_bi_interior`](Papers/arxiv_2202_08484/RegularAndPrime.lean)).

### 5. Quantifier range and `(0 ≠)` readings in Theorems 2.12, 2.18, 2.21, and 2.24

- **Compiled source**: `main.tex`, Section 2, Theorem 2.12 (lines 518–554), Theorem 2.18 (lines 765–803), Theorem 2.21 (lines 863–879), and Theorem 2.24 (lines 906–910).
- **Discrepancies**:
  1. **Quantifier over $S$ instead of $I$ in Theorem 2.18**: Items (2) and (3) of Theorem 2.18 read *"for all $(0 \ne) a \in S$"* rather than *"for all $(0 \ne) a \in I$"* (whereas the proof on lines 785–799 restricts $a$ to $I$). On the two-element semigroup [`MinIdealTypoSemigroup`](Papers/arxiv_2202_08484/MinimalAndGreen.lean), $\{z\}$ is a minimal interior ideal (`MinIdealTypoSemigroup.idealZ_isMinimal`) while $u \in S$ satisfies $S u S = \{z, u\} \ne \{z\}$ and $\mathrm{IN}(u) = \{z, u\} \ne \{z\}$ (`MinIdealTypoSemigroup.not_forall_univ_mul_singleton_mul_univ_eq`, `MinIdealTypoSemigroup.not_forall_eq_principalInteriorIdeal`).
  2. **Null-product cases under `(0 ≠)` readings in Theorems 2.12 and 2.18**: When the parenthetical `(0 ≠)` condition is interpreted for semigroups with zero (`SemigroupWithZero`, i.e., $0$-interior-simplicity and $0$-minimality), the characterizations via $\mathrm{IN}(a)$ hold unconditionally (`isZeroInteriorSimple_iff_forall_ne_zero_principalInteriorIdeal_eq_top`, `InteriorIdeal.isZeroMinimal_iff_forall_ne_zero_principalInteriorIdeal_eq`), whereas the $S a S$ characterizations fail on the two-element null semigroup `ZeroTwoSemigroup`: `ZeroTwoSemigroup` is $0$-interior-simple (`ZeroTwoSemigroup.isZeroInteriorSimple`) and has $S$ as a $0$-minimal interior ideal (`ZeroTwoSemigroup.top_isZeroMinimal`), yet $S \cdot 1 \cdot S = \{0\} \ne S$ (`ZeroTwoSemigroup.not_forall_ne_zero_sandwich_eq_top`, `ZeroTwoSemigroup.not_forall_mem_top_ne_zero_sandwich_eq`).
  3. **Zero element in Theorems 2.21 and 2.24**: In a nontrivial semigroup with zero, any $0$-minimal interior ideal $I$ contains $0$ (`InteriorIdeal.IsZeroMinimal.zero_mem`), and $\mathrm{IN}(0) = \{0\} \ne I$, so $I$ itself is never a single $\mathcal{I}$-class (`InteriorIdeal.IsZeroMinimal.not_isInteriorClass`); rather $I \setminus \{0\}$ is an $\mathcal{I}$-class (and a $\mathcal{J}$-class when $S$ is regular).
- **Amended statements**:
  - In the unpointed setting (semigroups without zero, with $a \in I$ in Theorem 2.18), all equivalences of Theorems 2.12, 2.18, 2.21, and 2.24 hold unconditionally (`isInteriorSimple_tfae`, `InteriorIdeal.isMinimal_tfae`, `InteriorIdeal.isMinimal_iff_isInteriorClass`, `isMinimal_iff_isGreenJClass_of_isRegular`).
  - In the with-zero setting, `S^2 ≠ {0}` (resp. $S I S \ne \{0\}$, in particular implied by $I^2 \ne \{0\}$) is the sharp additional condition for the $S a S$ clauses (`isZeroInteriorSimple_and_sq_ne_zero_iff_forall_ne_zero_sandwich_eq_top`, `InteriorIdeal.isZeroMinimal_and_univ_mul_mul_univ_ne_zero_iff_forall_ne_zero_sandwich_eq`, `InteriorIdeal.forall_ne_zero_sandwich_eq_of_isZeroMinimal_of_sq_ne_zero`), and `0`-minimality corresponds to $I \setminus \{0\}$ being an $\mathcal{I}$-class (`InteriorIdeal.isZeroMinimal_iff_sdiff_zero_isInteriorClass`, `isZeroMinimal_iff_sdiff_zero_isGreenJClass_of_isRegular`).

### 6. Claimed general inclusion $\mathcal{J} \subseteq \mathcal{I}$ and Theorem 2.22 proof citation

- **Compiled source**: `main.tex`, Section 2, line 859 and Theorem 2.22 proof (lines 891–896).
- **Note**: Line 859 states *"It is thus evident that $\mathcal{J} \subseteq \mathcal{I}$."* In an arbitrary semigroup $S$, the inclusion that holds universally is the opposite one, $\mathcal{I} \subseteq \mathcal{J}$ (`InteriorRel.greenJ`), since $\mathrm{IN}(a) \subseteq I(a)$ for all $a \in S$. Conversely, $\mathcal{J} \subseteq \mathcal{I}$ does not hold in general. Additionally, line 895 of the proof of Theorem 2.22 cites Theorem 2.22 itself when concluding $\mathcal{J} = \mathcal{I}$.
- **Lean counterexample**: [`ExJNotISemigroup`](Papers/arxiv_2202_08484/MinimalAndGreen.lean) is a five-element semigroup $\{0, e, g, a, b\}$ (with $\{e, g\} \cong \mathbb{Z}/2\mathbb{Z}$ acting on $\{a, b\}$ on the left and all products involving $0$ or left factors $a, b$ equal to $0$) in which $I(a) = \{0, a, b\} = I(b)$ so $a \mathrel{\mathcal{J}} b$ (`ExJNotISemigroup.greenJ_a_b`), while $\mathrm{IN}(a) = \{0, a\} \ne \{0, b\} = \mathrm{IN}(b)$ so $\neg(a \mathrel{\mathcal{I}} b)$ (`ExJNotISemigroup.not_interiorRel_a_b`, `ExJNotISemigroup.not_forall_greenJ_imp_interiorRel`).
- **Amended statements**: Theorem 2.22 (`IsRegular.greenJ_iff_interiorRel`) and Corollary 2.23 (`IsIntraRegular.greenJ_iff_interiorRel`) hold in full because in regular and intra-regular semigroups every principal interior ideal equals the corresponding principal two-sided ideal (`IsRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal`, `IsIntraRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal`).

## Source & Attribution

- **Title**: *Interior ideal in regular and intra regular semigroup*
- **Author(s)**: Susmita Mallick
- **Copyright**: Copyright © 2022 Susmita Mallick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.08484 (`arXiv:2202.08484` / `arXiv:2202.08484v1`); arXiv math.GR (2022), submitted 2022-02-17
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, examples, lemmas, propositions, theorems, and corollaries of Sections 1 and 2 of `arXiv:2202.08484v1` (`main.tex`). Every result is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no external axiomatic pillars.

For statements containing compiled-source discrepancies (such as the non-associative multiplication table in Example 1.2, the remark claiming prime interior ideals need not be strongly prime, the quantifier range in Theorem 2.18, the `0`-simple/`0`-minimal caveats under `(0 ≠)` readings, and the claimed general inclusion $\mathcal{J} \subseteq \mathcal{I}$), both explicit counterexamples and the sharp amended theorems are formalized; see `## Formalization Notes`.

## Module Map

| Source section / items | Lean module | Main declarations |
|:--- |:--- |:--- |
| Entrypoint umbrella | [`Papers/arxiv_2202_08484.lean`](Papers/arxiv_2202_08484/) | Re-exports all three paper modules |
| §1: Definitions, ideals, examples 1.2 & 1.5, lemmas 1.6–1.9, theorems 1.10–1.11 | [`Preliminaries.lean`](Papers/arxiv_2202_08484/Preliminaries.lean) | `InteriorIdeal`, `IsIntraRegular`, `IsDuo`, `principalInteriorIdeal`, `InteriorIdeal.IsPrime.isStronglyPrime`, `Ex12Semigroup`, `Ex15Elem`, `isRegular_iff_rightIdeal_inter_leftIdeal_eq_mul`, `isRegular_iff_forall_quasiIdeal_mul_univ_mul_eq`, `isRegular_iff_forall_biIdeal_mul_univ_mul_eq`, `BiIdeal.toQuasiIdealOfIsRegular`, `BiIdeal.toTwoSidedIdealOfIsRegularIsDuo` |
| §2 (Part A): Theorems 2.1–2.16, Definition 2.11 | [`RegularAndPrime.lean`](Papers/arxiv_2202_08484/RegularAndPrime.lean) | `InteriorIdeal.iInter`, `InteriorIdeal.restrictSubsemigroup`, `IsRegular.univ_mul_interiorIdeal_mul_univ_eq`, `isRegular_tfae_quasi_bi_interior`, `isRegular_tfae_left_right_interior`, `isIdeal_iff_isInteriorIdealSet_of_isRegular`, `isIdeal_iff_isInteriorIdealSet_of_isIntraRegular`, `IsIntraRegular.interiorIdeal_isSemiprime`, `isIntraRegular_iff_forall_interiorIdeal_isCompletelySemiprime`, `BiIdeal.toInteriorIdealOfIsRegularIsDuo`, `IsInteriorSimple`, `isInteriorSimple_tfae`, `IsZeroInteriorSimple`, `InteriorIdeal.IsStronglyIrreducible.isStronglyPrime`, `InteriorIdeal.exists_isIrreducible_le_notMem`, `isRegular_interiorIdeal_idempotent_tfae`, `interiorIdeal_total_tfae` |
| §2 (Part B): Definition 2.17, Theorems 2.18–2.24, Green's relations | [`MinimalAndGreen.lean`](Papers/arxiv_2202_08484/MinimalAndGreen.lean) | `InteriorIdeal.IsMinimal`, `InteriorIdeal.IsZeroMinimal`, `InteriorIdeal.isMinimal_tfae`, `forall_proper_isMinimal_iff_pairwise_disjoint`, `InteriorIdeal.isMinimal_iff_forall_principalInteriorIdeal_eq`, `InteriorRel`, `InteriorRel.greenJ`, `ExJNotISemigroup`, `InteriorIdeal.isMinimal_iff_isInteriorClass`, `IsRegular.greenJ_iff_interiorRel`, `IsIntraRegular.greenJ_iff_interiorRel`, `isMinimal_iff_isGreenJClass_of_isRegular` |

## Verification Summary

All paper modules are strictly scoped inside `namespace Papers.arxiv_2202_08484` and built on canonical `Semigroup` / `SemigroupWithZero` types, Mathlib pointwise set operations, and `PaperLib.GroupTheory.Semigroup` Green's relations and two-sided ideals. Non-vacuity and intended-domain realizations are checked on finite non-commutative regular, intra-regular, and interior-simple semigroups (`Semigroup.LeftZeroSemigroup Bool × Equiv.Perm (Fin 3)` and `AndBool × Equiv.Perm (Fin 3)`).
