# Constructing an Infinite Family of Quandles from a Quandle (`arXiv:2211.13360`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pedro Lopes and Manpreet Singh, *Constructing an infinite family of
quandles from a quandle* (`arXiv:2211.13360v1`, compiled from
`document.tex` up to `\end{document}` at line 2512). All sound
definitions, lemmas, propositions, theorems, and corollaries of the paper are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); Lemma
 is refuted as stated and sharply repaired (with
Theorem  proved in full via $2$-quandle
components; see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Constructing an infinite family of quandles from a quandle*
- **Author(s)**: Pedro Lopes, Manpreet Singh
- **Copyright**: Copyright © 2022 Pedro Lopes, Manpreet Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.13360 (`arXiv:2211.13360v1`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Quandle.InfiniteTypeIterNonIsoConjecture` (`PaperLib.Algebra.Quandle.Iteration`) — Section 7 Conjecture (`document.tex`, lines 1910–1912), passed as an explicit `Prop` hypothesis to `Papers.arxiv_2211_13360.isEmpty_conjN_neg_gl2_equiv_of_conjecture`, `Papers.arxiv_2211_13360.infiniteTypeIterNonIsoConjecture_diagClass`, `Papers.arxiv_2211_13360.infiniteTypeIterNonIsoConjecture_jordanClass`, `Papers.arxiv_2211_13360.infiniteTypeIterNonIsoConjecture_gl2`, and `Papers.arxiv_2211_13360.infiniteTypeIterNonIsoConjecture_pgl2`.

## Mathematical Conventions

- **Canonical carriers and convention**: All results are stated on Mathlib's left-distributive
  `Quandle` carrier together with `Subquandle`, `Quandle.Conj`, `Quandle.ConjN`, `Quandle.Core`,
  `Quandle.Dihedral`, `Shelf.Trivial`, `Rack.EnvelGroup`, `Quandle.Iter`, `Quandle.IsNQuandle`,
  `Quandle.type`, `Quandle.IsNConnected`, `Quandle.QuandleCat` (`PaperLib.Algebra.Quandle.Category`),
  `GL (Fin 2) ℂ`, and `PGL(2, ℂ)`. The paper's right-distributive operation $x * y$ corresponds
  literally to `y ◃ x`, and its $n$-conjugation operation $x *_n y = y^{-n} x y^n$ coincides with
  `Quandle.ConjN (-n) G` (which is canonically isomorphic to `Quandle.ConjN n G` via `g ↦ g⁻¹`).
  In Section 3, the right-conjugation presentation of $\mathrm{As}(Q)$ and right-acting
  composition on $\mathrm{Inn}(Q)$ correspond to `(Rack.EnvelGroup Q)ᵐᵒᵖ` and
  `(Rack.innerAutSubgroup Q)ᵐᵒᵖ` (`toEnvelGroupNegHom`, `innerAutSubgroupNegHom`,
  `envelToInnerAutOp`), alongside the left-conjugation companions and the counterexample
  `not_innerAut_hom_conjNNegOne_perm_fin3`.

## Formalization Notes

- **Count of trivial connected components in $\mathrm{Conj}_n(\mathrm{PGL}(2, \mathbb{C}))$**
  (Section 5, Lemma , `document.tex:1239–1244`,
  `arXiv:2211.13360v1`, and its invocation in Theorem ,
  `document.tex:1246–1251`):
  The compiled lemma asserts that $\mathrm{Conj}_n(\mathrm{PGL}(2, \mathbb{C}))$ has exactly $n$
  connected components that are trivial subquandles, counting the $n$ pairs $(1, \omega)$ with
  $\omega^n = 1$. However, in $\mathrm{PGL}(2, \mathbb{C})$ the conjugacy class $M_{[1, \omega]}$
  coincides with $M_{[1, \omega^{-1}]}$ because scaling $\mathrm{diag}(1, \omega)$ by $\omega^{-1}$
  yields $\mathrm{diag}(\omega^{-1}, 1)$, which is conjugate to $\mathrm{diag}(1, \omega^{-1})$.
  Inverse pairs $\{\omega, \omega^{-1}\}$ with $\omega \neq \pm 1$ therefore collapse to a single
  connected component, so the exact number of trivial connected components is $1 + \lfloor n / 2 \rfloor$,
  which disagrees with $n$ for every $n \ge 3$ (e.g., $2 \neq 3$ at $n = 3$) and agrees on
  consecutive even/odd integers ($1 + \lfloor 2k / 2 \rfloor = k + 1 = 1 + \lfloor (2k+1) / 2 \rfloor$).
  - **Standard-Lean-axioms disproofs and counterexamples** (`Papers/arxiv_2211_13360/InfFamilyPGL2.lean`):
    `Papers.arxiv_2211_13360.not_forall_natCard_trivialComponents_conjN_pgl2_eq`,
    `Papers.arxiv_2211_13360.pglDiagSubquandle_cubeRoot_eq_sq`,
    `Papers.arxiv_2211_13360.natCard_trivialComponents_conjN_three_pgl2`, and
    `Papers.arxiv_2211_13360.natCard_trivialComponents_conjN_ne_self_of_three_le`.
  - **Sharp repair and full recovery of the main theorem** (`Papers/arxiv_2211_13360/InfFamilyPGL2.lean`):
    `Papers.arxiv_2211_13360.natCard_trivialComponents_conjN_pgl2` proves the exact trivial-component
    count $1 + \lfloor n / 2 \rfloor$, and `Papers.arxiv_2211_13360.natCard_nQuandleComponents_conjN_pgl2`
    proves more generally that for all $k, n \ge 1$, $\mathrm{Conj}_n(\mathrm{PGL}(2, \mathbb{C}))$ has
    exactly $1 + \lfloor k n / 2 \rfloor$ connected components that are $k$-quandles. Taking $k = 2$
    yields exactly $n + 1$ involutory ($2$-quandle) connected components
    (`Papers.arxiv_2211_13360.natCard_nQuandleComponents_two_conjN_pgl2`), separating all distinct
    $m, n \ge 1$ and proving Theorem  as stated
    (`Papers.arxiv_2211_13360.isEmpty_conjN_neg_pgl2_equiv`,
    `Papers.arxiv_2211_13360.isEmpty_conjN_pgl2_equiv`,
    `Papers.arxiv_2211_13360.isEmpty_iter_conj_pgl2_equiv`, and
    `Papers.arxiv_2211_13360.exists_quandle_type_eq_top_pairwise_nonIso_iter`).

## Module Structure

All paper declarations live inside `namespace Papers.arxiv_2211_13360` and are re-exported by
`Papers/arxiv_2211_13360.lean` (building on reusable category infrastructure in
`PaperLib/Algebra/Quandle/Category.lean`):

| Paper Section | Lean Module | Key Results |
| :--- | :--- | :--- |
| Reusable library leaf | `PaperLib/Algebra/Quandle/Category.lean` | Concrete category `Quandle.QuandleCat`, isomorphism characterization, `iterFunctor`, `conjFunctor`, `conjNFunctor`, `coreFunctor`, `conjNFunctorIso` |
| Core setup | `Papers/arxiv_2211_13360/Defs.lean` | `QuandleCat` recall, `orbitSubquandle`, `nQuandleComponents`, `trivialComponents`, `conjClassSubquandle`, `diagClass`, `jordanClass`, `ThreeElementNonInjectiveAs`, `QuandleExpr`, `IsCanonicalLeftWord`, `IsNSubquandle` |
| Shared setup (Secs. 4–6) | `Papers/arxiv_2211_13360/GL2Classes.lean` | Conjugation equivalences, `Inn`-orbit component invariants, `GL(2, ℂ)` conjugacy classification, scaling isomorphisms |
| Sections 1–2 (`L164–317`) | `Papers/arxiv_2211_13360/Preliminaries.lean` | Quandle preliminaries & examples (`Core ℂˣ`, non-injective `As(Q)`), Winker  & canonical left-associated forms, Latin & $n$-connectedness criteria |
| Section 3 (`L319–392`) | `Papers/arxiv_2211_13360/IteratedQuandles.lean` | Iterated quandle axioms & type behavior, `QuandleCat` functors, `As`/`Inn` homomorphisms |
| Section 4.0–4.1 (`L397–669`) | `Papers/arxiv_2211_13360/GL2ConnectedDistinct.lean` | Non-triviality & infiniteness of nontrivial components, Lemmas  and , $2$-connectedness of $M_{\mu_1, \mu_2}$ for $\mu_1 \neq \pm\mu_2$ |
| Section 4.2–4.3 (`L671–1012`) | `Papers/arxiv_2211_13360/GL2ConnectedOppositeAndJordan.lean` | $2$-connectedness of $M_{1, -1}$ and $M_{\mu, -\mu}$, centralizer remarks, $2$-connectedness of $M_1$ and $M_\mu$ |
| Section 5 (`GL(2, ℂ)`, `L1018–1190`) | `Papers/arxiv_2211_13360/InfFamilyGL2.lean` | $n$-th roots in `GL(2, ℂ)`, $\mathrm{Cl}(A) = \mathrm{Cl}(A, n)$, connected components of $\mathrm{Conj}_n(\mathrm{GL}(2, \mathbb{C}))$, infinite type of $M_\mu$, $n$-subquandle criteria, $\mathrm{Conj}(\mathrm{GL}(2, \mathbb{C})) \not\cong \mathrm{Conj}_n(\mathrm{GL}(2, \mathbb{C}))$ |
| Section 5 (`PGL(2, ℂ)`, `L1191–1256`) | `Papers/arxiv_2211_13360/InfFamilyPGL2.lean` | $n$-th roots & connected components in `PGL(2, ℂ)`, $k$-quandle component count $1 + \lfloor k n / 2 \rfloor$, disproof and sharp repair for trivial-component count $1 + \lfloor n / 2 \rfloor$, pairwise non-isomorphism of $\mathrm{Conj}_n(\mathrm{PGL}(2, \mathbb{C}))$ |
| Section 6.1–6.7 (`L1257–1364`) | `Papers/arxiv_2211_13360/Classification.lean` | $M_\mu \not\cong M_{\mu_1, \mu_2}$, primitive-root non-isomorphism, $n$-th power isomorphism lifting (, , Cor. 6.5), maximal trivial subquandle cardinalities $2$ and $|\mathbb{R}|$ (Props. 6.6–6.7) |
| Section 6.8–7 (`L1365–1933`) | `Papers/arxiv_2211_13360/Rigidity.lean` | Non-commuting two-step stabilizer pairs, $R_3$ subquandle dichotomy, and Section 7 conjecture specializations |
| Entrypoint | `Papers/arxiv_2211_13360.lean` | Public re-export of all paper modules |
