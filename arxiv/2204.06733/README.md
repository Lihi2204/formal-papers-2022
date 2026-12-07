# Cyclic Negations and Four-valuedness (`arXiv:2204.06733v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the four-valued cyclic-negation logics $\mathbf{CNL}_4^2$ and
$\mathbf{CNLL}_4^2$, their binary consequence calculi, classical logic embedding, and soundness
and completeness metatheory.

## Formalization Notes

### Statement and Proof Discrepancies (`arXiv:2204.06733v1`)

All observations below refer strictly to the compiled source
`paper36.tex` (`arXiv:2204.06733v1`, Oleg Grigoriev and Dmitry
Zaitsev, *Cyclic Negations and Four-valuedness*, EPTCS 358, 2022, pp. 216–226). Both items are
slips in intermediate proofs; the stated theorems themselves remain valid.

### 1. Value-Equality and $v_3^-$ Rotation Claims for $\mathbf{CNLL}_4^2$ in Lemma 3.5

- **Source location**: `paper36.tex`, proof of Lemma 3.5 (`arXiv:2204.06733v1`), Eq. (1)
  (line 284) and table `($\star$)` (lines 305–320).
- **Source claim**: Given a valuation $v : PV \to \mathscr{U}$ with classical ($4\mathcal{Q}$),
  $\mathbf{CNL}_4^2$-, and $\mathbf{CNLL}_4^2$-extensions $v_1, v_2, v_3$, Eq. (1) in the proof
  of Lemma 3.5 writes
  $$v_1(A) = v_2(\Phi(A)) = v_3(\Phi(A))$$
  for all $A \in \mathcal{LC}$, and table `($\star$)` states that $v^+$ and $v^-$ induce matching
  rotations for all three extensions $v_1, v_2, v_3$.
- **Note**: While both $v_1(A) = v_2(\Phi(A))$ and table `($\star$)` hold identically for
  $v_1$ and $v_2$ (`Papers.arxiv_2204_06733.evalFourQ_eq_evalCNL_translate`,
  `Papers.arxiv_2204_06733.evalCNL_translate_rotCW`,
  `Papers.arxiv_2204_06733.evalCNL_translate_rotCCW`), and the $v_3^+$ column of table
  `($\star$)` also holds for $\mathcal{M}^{\mathbf{CNLL}_4^2}$
  (`Papers.arxiv_2204_06733.evalCNLL_translate_rotCW`), neither $v_1(A) = v_3(\Phi(A))$ nor the
  $v_3^-$ column of table `($\star$)` holds in general for $\mathcal{M}^{\mathbf{CNLL}_4^2}$,
  because meet and join in $4\mathcal{LQ}$ differ from those in $4\mathcal{Q}$ on
  $\{\mathbf{TU}, \mathbf{FU}\}$. Taking $A = p_0 \wedge p_1$ and $v(p_0) = \mathbf{TU}$,
  $v(p_1) = \mathbf{FU}$:
  - $v_1(A) = \mathbf{TU} \sqcap_{4\mathcal{Q}} \mathbf{FU} = \mathbf{F}$, whereas
    $v_3(\Phi(A)) = \mathbf{TU} \sqcap_{4\mathcal{LQ}} \mathbf{FU} = \mathbf{FU}$.
  - Table `($\star$)` predicts $v_3^-(\Phi(A)) = \mathbf{T}$ whenever $v_3(\Phi(A)) = \mathbf{FU}$,
    whereas $v^-(p_0) = \mathbf{F}$ and $v^-(p_1) = \mathbf{T}$ yield
    $v_3^-(\Phi(A)) = \mathbf{F} \sqcap_{4\mathcal{LQ}} \mathbf{T} = \mathbf{F} \neq \mathbf{T}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2204_06733.exists_not_evalFourQ_eq_evalCNLL_translate`
    (`Papers/arxiv_2204_06733/ClassicalEmbedding.lean`)
  - `Papers.arxiv_2204_06733.exists_not_rotCCW_evalCNLL_translate`
    (`Papers/arxiv_2204_06733/ClassicalEmbedding.lean`)
- **Valid partial rotation retained**:
  - `Papers.arxiv_2204_06733.evalCNLL_translate_rotCW`
    (`Papers/arxiv_2204_06733/ClassicalEmbedding.lean`) confirms that the $v_3^+$ column of table
    `($\star$)` holds unconditionally for $\mathbf{CNLL}_4^2$.
- **Amended invariant and statement**: Although $v_3(\Phi(A))$ need not equal $v_1(A)$ inside the
  non-designated region $\{\mathbf{F}, \mathbf{FU}\}$, membership in the designated set
  $\mathcal{D} = \{\mathbf{T}, \mathbf{TU}\}$ is invariant across all valuations:
  $$v_3(\Phi(A)) \in \mathcal{D} \iff v_1(A) \in \mathcal{D} \iff v_2(\Phi(A)) \in \mathcal{D}$$
  (`Papers.arxiv_2204_06733.evalCNLL_translate_isDesignated_iff`,
  `Papers.arxiv_2204_06733.evalCNLL_translate_isDesignated_iff_cnl`). This immediately yields
  $\Phi(A) \vDash_{\mathbf{CNLL}_4^2} \Phi(B) \iff \Phi(A) \vDash_{\mathbf{CNL}_4^2} \Phi(B)$
  without invoking Eq. (1) or $v_3^-$, so Lemma 3.5 itself remains valid
  (`Papers.arxiv_2204_06733.classical_semConseq_iff_cnll`,
  `Papers.arxiv_2204_06733.classical_semConseq_iff_cnl_and_cnll`).

### 2. Logic Subscript Slip in the Proof of Completeness for $\mathbf{CNL}_4^2$

- **Source location**: `paper36.tex`, proof of Theorem 4.8 (`arXiv:2204.06733v1`), line 476.
- **Source claim**: Starting from a sequent $A \vdash B$ that is not $\mathbf{CNL}_4^2$-provable,
  the proof constructs a $c$-normal prime $\mathbf{CNL}_4^2$-theory $\alpha$ and canonical
  $\mathbf{CNL}_4^2$-valuation $v^c$ with $v^c(A) \in \mathcal{D}$ and $v^c(B) \notin \mathcal{D}$,
  and then writes "so $A \not\vDash_{\mathbf{CNLL}_4^2} B$" instead of
  "$A \not\vDash_{\mathbf{CNL}_4^2} B$".
- **Note**: Unprovability in $\mathbf{CNL}_4^2$ does not entail semantic invalidity in
  $\mathbf{CNLL}_4^2$, since the two logics are mutually incomparable. For instance,
  ${\sim}(p_0 \vee p_1) \nvdash_{\mathbf{CNL}_4^2} {\sim}p_0 \vee p_1$ holds by
  $\mathbf{CNL}_4^2$-soundness (at $v(p_0) = \mathbf{TU}, v(p_1) = \mathbf{FU}$), yet
  ${\sim}(p_0 \vee p_1) \vDash_{\mathbf{CNLL}_4^2} {\sim}p_0 \vee p_1$ (schema `(c5)`).
- **Lean counterexample**:
  - `Papers.arxiv_2204_06733.Formula.exists_not_provable_cnl_semConseq_cnll`
    (`Papers/arxiv_2204_06733/SoundnessCompleteness.lean`)
- **Amended proof and statement**: Interpreting $v^c$ in $\mathcal{M}^{\mathbf{CNL}_4^2}$ gives
  $A \not\vDash_{\mathbf{CNL}_4^2} B$, establishing Theorem 4.8 for
  $\mathbf{CNL}_4^2$ (`Papers.arxiv_2204_06733.Formula.completeness`,
  `Papers.arxiv_2204_06733.Formula.provable_iff_semConseq`).

## Source & Attribution

- **Title**: *Cyclic Negations and Four-valuedness*
- **Authors**: Oleg Grigoriev and Dmitry Zaitsev
- **Copyright**: Copyright © 2022 Oleg Grigoriev and Dmitry Zaitsev (licensed under CC BY 4.0)
- **Source**: [arXiv:2204.06733](https://arxiv.org/abs/2204.06733) (version `arXiv:2204.06733v1`);
  published in *Electronic Proceedings in Theoretical Computer Science* (EPTCS) 358, 2022,
  pp. 216–226, DOI: [`10.4204/EPTCS.358.16`](https://doi.org/10.4204/EPTCS.358.16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source paper and this formalization are provided without
  warranties of any kind (see Section 5 of the CC BY 4.0 legal code).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an
  AI-generated formalization adapted from the source preprint `arXiv:2204.06733v1`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Full compiled-source coverage**: Every formalizable definition, proposition, lemma, theorem,
  and corollary in the compiled source `paper36.tex`
  (`arXiv:2204.06733v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) with zero `sorry`s and no additional axioms or conjectures.
- **Extensions and generalizations**:
  - Formulas `Papers.arxiv_2204_06733.Formula V` and
    `Papers.arxiv_2204_06733.ClassicalFormula V` are parameterized over an arbitrary variable
    type `V : Type*` rather than only a denumerable variable set $PV$; the Extension Lemma
    (`Papers.arxiv_2204_06733.Formula.exists_cNormal_prime_theory`) is proved via Zorn's lemma
    and applies to arbitrary `V`.
  - Although Section 4 of `arXiv:2204.06733v1` explicitly writes out soundness and completeness
    for $\mathbf{CNL}_4^2$ (having stated completeness for both logics in the abstract and
    uniformity of the Extension Lemma), this formalization proves soundness, the Extension Lemma,
    the Canonical Valuation Lemma (including uniqueness of the canonical valuation,
    `Papers.arxiv_2204_06733.Formula.canonicalVal_unique`), and completeness uniformly for
    **both** $\mathbf{CNL}_4^2$ and $\mathbf{CNLL}_4^2$.
  - Both formulations of the classical binary consequence system $C$ mentioned in Section 3
    (contraposition vs. De Morgan laws with excluded middle) are formalized, proved mutually
    equivalent, and shown sound and complete with respect to Boolean valuations in both
    $4\mathcal{Q}$ and `{true, false}`.
- **Intermediate proof discrepancies**: Two slips in intermediate proofs of `arXiv:2204.06733v1`
  are documented with compiling Lean counterexamples and amended statements in
  [Formalization Notes](#formalization-notes), including the contrast between the valid $v_3^+$ rotation identity
  (`Papers.arxiv_2204_06733.evalCNLL_translate_rotCW`) and the failing $v_3^-$ column
  (`Papers.arxiv_2204_06733.exists_not_rotCCW_evalCNLL_translate`). All theorem statements in
  the paper remain valid.

## Module Architecture & Section Mapping

| Source section (`paper36.tex`) | Mathematical content | Lean module & declarations |
|:--- |:--- |:--- |
| §2.1 (line 94) | Prime filters $\{\mathbf{T}, \mathbf{TU}\}$ and $\{\mathbf{T}, \mathbf{FU}\}$ of $4\mathcal{Q}$ | `ClassicalEmbedding.lean`: `Papers.arxiv_2204_06733.FourQ.designatedPFilter`, `Papers.arxiv_2204_06733.FourQ.nonAntiDesignatedPFilter`, `Papers.arxiv_2204_06733.FourQ.isPrime_pfilter_iff` |
| §2.2 (lines 98–170, Figure 1) | Truth values $\mathscr{U}$, $\mathcal{D}$, powerset bridge over $\{\mathbf{T}, \mathbf{U}\}$, lattices $4\mathcal{Q} \simeq_o \mathcal{FOUR}$ and $4\mathcal{LQ} \simeq_o \mathrm{Fin}\ 4$, matrices $\mathcal{M}^{\mathbf{CNL}_4^2}$ / $\mathcal{M}^{\mathbf{CNLL}_4^2}$, $\vDash_L$ | `Semantics.lean`: `Papers.arxiv_2204_06733.FourVal`, `Papers.arxiv_2204_06733.BasisVal`, `Papers.arxiv_2204_06733.FourVal.toBasisSet`, `Papers.arxiv_2204_06733.FourVal.cyclicNeg`, `Papers.arxiv_2204_06733.FourQ`, `Papers.arxiv_2204_06733.FourLQ`, `Papers.arxiv_2204_06733.Formula`, `Papers.arxiv_2204_06733.CyclicLogic`, `Papers.arxiv_2204_06733.Formula.eval`, `Papers.arxiv_2204_06733.Formula.SemConseq` |
| §3 (lines 174–239) | Binary consequence calculi, list proofs, common `(a1)`–`(a10)`, `(r1)`–`(r4)`, `(b1)`–`(b2)`, `(c1)`–`(c8)` | `ProofSystem.lean`: `Papers.arxiv_2204_06733.CommonAxiom`, `Papers.arxiv_2204_06733.CNLAxiom`, `Papers.arxiv_2204_06733.CNLLAxiom`, `Papers.arxiv_2204_06733.LogicAxiom`, `Papers.arxiv_2204_06733.CyclicDeriv`, `Papers.arxiv_2204_06733.Formula.Provable`, `Papers.arxiv_2204_06733.Formula.IsProofListFor`, `Papers.arxiv_2204_06733.Formula.provable_iff_exists_isProofListFor` |
| §3, Proposition 3.3 & Proposition 3.4 | Half De Morgan laws in $\mathbf{CNL}_4^2$; double-negation De Morgan laws and tertium non datur in both logics | `ProofSystem.lean`: `Papers.arxiv_2204_06733.Formula.provable_cnl_halfdm_one`, `Papers.arxiv_2204_06733.Formula.provable_cnl_halfdm_two`, `Papers.arxiv_2204_06733.Formula.provable_de1_left`, `Papers.arxiv_2204_06733.Formula.provable_de1_right`, `Papers.arxiv_2204_06733.Formula.provable_de2_left`, `Papers.arxiv_2204_06733.Formula.provable_de2_right`, `Papers.arxiv_2204_06733.Formula.provable_tertium` |
| §3 (lines 262–333), Lemma 3.5 & Corollary 3.6 | Classical system $C$ and De Morgan variant, translation $\Phi$, rotations $v^+, v^-$, semantic and syntactic embedding | `ClassicalEmbedding.lean` & `SoundnessCompleteness.lean`: `Papers.arxiv_2204_06733.ClassicalFormula`, `Papers.arxiv_2204_06733.ClassicalDeriv`, `Papers.arxiv_2204_06733.ClassicalDeMorganDeriv`, `Papers.arxiv_2204_06733.ClassicalFormula.provable_iff_deMorganProvable`, `Papers.arxiv_2204_06733.ClassicalFormula.translate`, `Papers.arxiv_2204_06733.evalCNLL_translate_rotCW`, `Papers.arxiv_2204_06733.classical_semConseq_iff_cnl_and_cnll`, `Papers.arxiv_2204_06733.ClassicalFormula.provable_iff_provable_translate` |
| §4.1, Lemma 4.1 & Theorem 4.2 | Local soundness of all schemata/rules and global soundness for $\mathbf{CNL}_4^2$ and $\mathbf{CNLL}_4^2$ | `SoundnessCompleteness.lean`: `Papers.arxiv_2204_06733.Formula.localSoundness_axioms`, `Papers.arxiv_2204_06733.Formula.soundness`, `Papers.arxiv_2204_06733.Formula.soundness_of_isProofListFor` |
| §4.2, Definition 4.3 & Lemma 4.4 | Theories, prime theories, $c$-normal theories, Extension Lemma | `SoundnessCompleteness.lean`: `Papers.arxiv_2204_06733.Formula.IsTheory`, `Papers.arxiv_2204_06733.Formula.IsPrimeTheory`, `Papers.arxiv_2204_06733.Formula.IsCNormalTheory`, `Papers.arxiv_2204_06733.Formula.exists_cNormal_prime_theory` |
| §4.3, Lemma 4.5, Definition 4.6, Lemma 4.7, Theorem 4.8 | Anti-designated set $\mathcal{A}$ biconditionals, canonical valuation $v^c$ and uniqueness, Canonical Valuation Lemma, Completeness for both logics, separation | `Semantics.lean` (`Papers.arxiv_2204_06733.Formula.evalCNL_*_isAntiDesignated_iff`, `Papers.arxiv_2204_06733.Formula.evalCNLL_*_isAntiDesignated_iff`, `Papers.arxiv_2204_06733.Formula.exists_cnlSemConseq_not_cnllSemConseq`, `Papers.arxiv_2204_06733.Formula.exists_cnllSemConseq_not_cnlSemConseq`) & `SoundnessCompleteness.lean` (`Papers.arxiv_2204_06733.Formula.canonicalVal`, `Papers.arxiv_2204_06733.Formula.canonicalVal_unique`, `Papers.arxiv_2204_06733.Formula.eval_canonicalVal_iff`, `Papers.arxiv_2204_06733.Formula.completeness`, `Papers.arxiv_2204_06733.Formula.provable_iff_semConseq`, `Papers.arxiv_2204_06733.Formula.exists_cnlProvable_not_cnllProvable`, `Papers.arxiv_2204_06733.Formula.exists_cnllProvable_not_cnlProvable`) |
| Umbrella module | Unified export of all four submodules | `Papers/arxiv_2204_06733.lean` |
