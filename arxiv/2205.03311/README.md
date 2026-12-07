# One-Sorted Program Algebras (`arXiv:2205.03311`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *One-sorted Program Algebras* by Igor Sedlár and Johann J. Wannenburg
(`arXiv:2205.03311v1`), covering Sections 2–7 and Appendix A unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), including full self-contained proofs of
Kozen's (1994) completeness theorem for Kleene algebras and Kozen–Smith's (1997) relational
completeness theorem for Kleene algebras with tests.

## Module Structure

- `Papers/arxiv_2205_03311.lean`: top-level export importing all six submodules.
- `Papers/arxiv_2205_03311/Defs.lean`: core algebraic structures built over Mathlib's
  `KleeneAlgebra`, `BooleanAlgebra`, `SetRel`, and `IsQuantale` — `KAT`, `JoinCompleteKA`,
  `RelKA`, `SubRelKA`, `RelKAT`, `Predomain`, `DomainOp`, `KAD`, `KAt`, `SKAt`, `ExpandsTo`,
  `ResKA`, and `ResKAt`.
- `Papers/arxiv_2205_03311/DomainAndKAt.lean`: Sections 3, 4, 5, 7, and Appendix A — domain and
  antidomain theory (Desharnais–Struth), `KAD → KAt`, `KAt` test Boolean algebra (P1), expansions
  of arbitrary Kleene algebras to `KAt` and `sKAt` (P2, P3), locality obstructions, residuated
  `KAt`s (Theorem 8, non-residuated KA witness `FinOrUnivKA`), and finite counterexamples `A3`,
  `A4Printed`, and `A4Repaired`.
- `Papers/arxiv_2205_03311/MatrixKA.lean`: pointwise matrix order `MatLE`, recursive Kleene star
  `matStar` and `matStarFintype` over any `KleeneAlgebra`, matrix bisimulation, and regular
  expression evaluation `kaEval`.
- `Papers/arxiv_2205_03311/KozenCompleteness.lean`: unconditional proof of Kozen's (1994)
  completeness theorem (`kaEval_eq_of_matches'_eq`) via `ε`-free NFA conversion, powerset
  determinization, Myhill–Nerode minimization, and matrix bisimulation.
- `Papers/arxiv_2205_03311/KATCompleteness.lean`: Section 2 two-sorted KAT syntax and equational
  theories (`KATTheory`, `RKATTheory`, `FullRKATTheory`), together with an unconditional proof of
  Kozen–Smith's (1997) relational completeness theorems (`kat_eq_iff_fullRelKAT_eq` and
  `kat_eq_iff_rkat_eq`).
- `Papers/arxiv_2205_03311/Embedding.lean`: Section 6 one-sorted `KAt` syntax, translation `tr`,
  Property (P4) (`EmbedsKAT`), `KATLike` and `RKATLike` embedding theorems, `katLike_katClass`,
  counterexamples for the remark at `main.tex:364` and the literal `RKATLike` statement at
  `main.tex:382–384`, sharp `FullRKATLike` repair establishing Property (P4) for `sKAt` and `KAD`,
  and joint non-vacuity witnesses (`nonvacuity_witnesses`).

## Coverage Map

All declarations live in `namespace Papers.arxiv_2205_03311`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §2 Definition 1 (KA & KAT, lines 82–97) | `KleeneAlgebra` (Mathlib), `kstar_mul_le_of_add_le`, `mul_kstar_le_of_add_le`, `KAT`, `KAT.Test`, `KAT.instBooleanAlgebraTest`, `KAT.ofBooleanSubalgebra` |
| §2 Relational KA, KA→KAT, Relational KAT (lines 98–100) | `RelKA`, `RelKA.instJoinCompleteKA`, `SubRelKA`, `SubRelKA.instKleeneAlgebra`, `KAT.ofKleeneAlgebra`, `RelKA.fullKAT`, `RelKAT`, `RelKAT.ofFull` |
| §2 Two-sorted KAT syntax, valuations, $\mathsf{KAT}$ & $\mathsf{rKAT}$ (lines 102–113) | `TestTerm`, `KATTerm`, `KATValuation`, `TestTerm.eval`, `KATTerm.eval`, `KATHolds`, `KATTheory`, `RKATTheory`, `FullRKATTheory` |
| §2 / §6 Kozen–Smith completeness $\mathsf{KAT} = \mathsf{rKAT}$ (lines 115, 366) | `kaEval_eq_of_matches'_eq`, `kat_eq_iff_fullRelKAT_eq`, `kat_eq_iff_rkat_eq` |
| §3 Relational domain & Definition 2 (predomain, domain, lines 121–142) | `RelKA.domRel`, `Predomain`, `DomainOp`, `RelKA.toKAD_d_eq_domRel` |
| §3 Proposition 1 (lines 144–150) | `DomainOp.range_d_closed`, `DomainOp.Image`, `DomainOp.instDistribLatticeImage`, `DomainOp.instBoundedOrderImage` |
| §3 Definition 3, Lemma 1, Theorem 1 (KAD, lines 155–171) | `KAD`, `KAD.d`, `KAD.toDomainOp`, `KAD.isCompl_a_d`, `KAD.instBooleanAlgebraTest` |
| §3 Desharnais–Struth Thm. 8.5 & Prop. 5.3 (lines 173–174) | `DomainOp.eq_of_isCompl_negCone`, `KAD.mem_range_d_of_isCompl_negCone`, `A3.no_domainOp`, `A3.no_kad`, `A4Repaired.predomain_not_mul_closed` |
| §4 Definition 4 & Example 1 (KAt & relational KAt, lines 196–214) | `KAt`, `RelKA.toKAt` |
| §4 Proposition 2 ("Every KAD is a KAt", lines 218–223) | `KAD.toKAt`, `KAD.toKAt_t`, `KAD.toKAt_t'` |
| §4 Lemma 2 (lines 227–232) | `KAt.range_t_closed` |
| §4 Theorem 2 (P1, lines 236–241) | `KAt.toKAT`, `KAt.Test`, `KAt.instBooleanAlgebraTest` |
| §4 Theorem 3 (P2 & P3, lines 243–263) | `KAt.ofKleeneAlgebra`, `exists_skat_testAlg_ne_maxBoolSubalg` |
| §5 Definition 5 & derived properties (sKAt, lines 271–286) | `SKAt`, `SKAt.t_mono`, `SKAt.t_le_of_le_t_mul`, `SKAt.toPredomain` |
| §5 P2/P3 for sKAt & locality obstructions (line 288) | `SKAt.ofKleeneAlgebra`, `exists_skat_testAlg_ne_maxBoolSubalg`, `A3.no_skat_with_locality`, `SKAt.locality_forces_maxBoolSubalg` |
| §6 Expansion & Definition 6 (KAT-like, lines 294–305) | `ExpandsTo`, `expandsTo_neg_eq_t'`, `KATLike` |
| §6 Theorem 4 (KAT-like ⇒ P4, Eq. (24), lines 307–343) | `KAtTerm`, `KAtValuation`, `KAtTerm.eval`, `KAtHolds`, `KAtClassTheory`, `trTest`, `tr`, `EmbedsKAT`, `eval_eq_tr_of_expandsTo`, `eval_ofKAtValuation`, `KATLike.embedsKAT` |
| §6 Theorem 5 ($\mathbf{KAt}$ is KAT-like, lines 345–362) | `katExpansion`, `katExpansion_expandsTo`, `katLike_katClass`, `embedsKAT_katClass` |
| §6 Remark on `katExpansion` (line 364) | `katExpansion_left_preserver`, `katExpansion_not_least_left_preserver` (see Formalization Notes) |
| §6 Definition 7 & Theorem 6 (lines 368–380) | `RKATLike`, `rkatLike_katClass`, `RKATLike.embedsKAT` |
| §6 Theorem 7 ($\mathbf{sKAt}$ and $\mathbf{KAD}$ & P4, lines 382–392) | `not_rkatLike_kadClass`, `not_rkatLike_skatClass`, `FullRKATLike`, `FullRKATLike.embedsKAT`, `fullRKATLike_skatClass`, `fullRKATLike_kadClass`, `embedsKAT_skatClass`, `embedsKAT_kadClass` (see Formalization Notes) |
| §7 Definitions 8–9 & Proposition 3 (ResKA & ResKAt, lines 400–423) | `ResKA`, `ResKAt`, `ResKAt.t'`, `ResKAt.toKAt` |
| §7 Theorem 8 (lines 425–435) | `JoinCompleteKA`, `JoinCompleteKA.toResKA`, `JoinCompleteKA.toResKAt` |
| §7 Non-residuated KA remark (line 438) | `FinOrUnivKA`, `FinOrUnivKA.not_resKA`, `FinOrUnivKA.not_resKAt` |
| Appendix A Counterexample $\mathscr{A}_3$ (lines 554–592) | `A3`, `A3.predomain`, `A3.predomain_not_locality`, `A3.no_domainOp`, `A3.no_kad`, `A3.no_skat_with_locality` |
| Appendix A Counterexample $\mathscr{A}_4$ (lines 593–635) | `A4Printed`, `A4Printed.d_two_mul_self_eq`, `A4Repaired`, `A4Repaired.predomain`, `A4Repaired.predomain_not_mul_closed` (see Formalization Notes) |

## Formalization Notes

During formalization of `arXiv:2205.03311v1`, three localized discrepancies were identified in the
source preprint (`main.tex`). Each is witnessed by a compiling counterexample under standard Lean
axioms and, where relevant, paired with a sharp repair that preserves all main results of the
paper:

1. **Section 6, Theorem 7 ("$\mathbf{sKAt}$ and $\mathbf{KAD}$ are rKAT-like", `main.tex:382–384`,
   `arXiv:2205.03311v1`):**
   Under the paper's definition of relational KAT (`main.tex:98–100`: a relational KA equipped with
   an arbitrary Boolean subalgebra $B$ of its negative cone) and expansion (`main.tex:294–297`:
   $B = t(K)$), the relational domain/antidomain construction in the proof (`main.tex:386–390`)
   always yields the full negative cone $t(K) = \{R \mid R \le 1\}$, rather than an arbitrary
   proper subalgebra $B$. In fact, neither $\mathbf{KAD}$ nor $\mathbf{sKAt}$ is rKAT-like under
   the literal definition:
   - `Papers.arxiv_2205_03311.not_rkatLike_kadClass` disproves `RKATLike KADClass` using the
     full relational KA over `ULift Bool` with $B = \{0, 1\}$, since Desharnais–Struth Theorem 8.5
     (`KAD.mem_range_d_of_isCompl_negCone`) forces every complemented element of the negative cone
     into $d(K)$.
   - `Papers.arxiv_2205_03311.not_rkatLike_skatClass` disproves `RKATLike SKAtClass` using the
     full relational KA over `ULift ℕ` with $B$ the finite/cofinite subsets of $\mathrm{id}_S$:
     any expanding `SKAt` must assign $t(\{(2n, 2n)\}) = 1$ (by left preserver), contradicting
     least-left-preserver on $t(\{(2n+1, 2n+1)\}) \cdot \{(2n, 2n)\} = 0$.
   - **Repair:** Restricting (P2b) to *full* relational KATs (`RelKA.fullKAT S`, where
     $B = \{R \mid R \le 1\}$) gives `FullRKATLike`. Because Kozen–Smith's completeness theorem
     already holds for full relational KATs (`kat_eq_iff_fullRelKAT_eq`), `FullRKATLike.embedsKAT`
     together with `fullRKATLike_skatClass` and `fullRKATLike_kadClass` establishes Property (P4)
     unconditionally for both `sKAt` (`embedsKAT_skatClass`) and `KAD` (`embedsKAT_kadClass`).
     The literal statement of Theorem 6 is also proved as `RKATLike.embedsKAT`.

2. **Section 6, Remark after Theorem 5 (`main.tex:364`, `arXiv:2205.03311v1`):**
   The remark states that the expansion `katExpansion ℬ` constructed in Theorem 5
   (`main.tex:345–362`) satisfies both Eq. (20) ($x \le t(x) x$) and Eq. (21)
   ($t(t(x) y) \le t(x)$). While Eq. (20) holds in full generality
   (`Papers.arxiv_2205_03311.katExpansion_left_preserver`), Eq. (21) does not:
   `Papers.arxiv_2205_03311.katExpansion_not_least_left_preserver` constructs a counterexample in
   `RelKA.fullKAT Bool` with $x = \{(\mathrm{false}, \mathrm{false})\} \in B$ and
   $y = \{(\mathrm{false}, \mathrm{true})\} \notin B$, for which $t(x) y = y \notin B$ and thus
   $t(t(x) y) = 1 \not\le x = t(x)$. No downstream theorem relies on this remark.

3. **Appendix A, Counterexample $\mathscr{A}_4$ (`main.tex:593–635`, `arXiv:2205.03311v1`):**
   The text at `main.tex:593` explains that in $\mathscr{A}_4$, $d(2) = 3 \ne 2 = d(2) d(2) \notin
   d(A_4)$, illustrating that for a predomain $d$ the image $d(K)$ need not be closed under
   multiplication and $d(x) = d(x) d(x)$ may fail (Section 3, footnote 1, `main.tex:173`). However,
   the printed multiplication table at `main.tex:619` specifies $3 \cdot 3 = 3$ (and
   $2 \cdot 2 = 2 \cdot 3 = 0$), which gives $d(2) \cdot d(2) = 3 \cdot 3 = 3 = d(2)$ and makes
   $d(A_4) = \{0, 3, 1\}$ closed under multiplication (`Papers.arxiv_2205_03311.A4Printed.d_two_mul_self_eq`).
   - **Repair:** Modifying the multiplication on $\{2, 3\}$ so that $2 \cdot 2 = 2 \cdot 3 =
     3 \cdot 2 = 3 \cdot 3 = 2$ on the same chain $0 < 2 < 3 < 1$ with the same star ($x^* = 1$)
     and predomain ($d(0)=0$, $d(2)=3$, $d(3)=1$, $d(1)=1$) yields a valid Kleene algebra with
     predomain (`A4Repaired`, `A4Repaired.predomain`) in which $d(2) = 3 \ne 2 = d(2) \cdot d(2)
     \notin d(A_4)$ (`Papers.arxiv_2205_03311.A4Repaired.predomain_not_mul_closed`).

## Source & Attribution

- **Title**: *One-sorted Program Algebras*
- **Author(s)**: Igor Sedlár, Johann J. Wannenburg
- **Copyright**: Copyright © 2022 Igor Sedlár, Johann J. Wannenburg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.03311 (`arXiv:2205.03311v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
