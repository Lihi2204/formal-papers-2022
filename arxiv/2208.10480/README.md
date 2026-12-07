# Regular Languages Defined by First-Order Formulas Without Quantifier Alternation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms of Andreas Krebs and Howard Straubing,
*Regular languages defined by first-order formulas without quantifier alternation*
(`arXiv:2208.10480`).

## Source & Attribution

- **Title**: *Regular languages defined by first-order formulas without quantifier alternation*
- **Author(s)**: Andreas Krebs, Howard Straubing
- **Copyright**: Copyright © 2022 Andreas Krebs, Howard Straubing (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.10480 (`arXiv:2208.10480v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization proves unconditionally under standard Lean axioms every result of
`arXiv:2208.10480`:

- Over any finite alphabet `A`, first-order logic over words with arbitrary numerical predicates
  (`𝒩`) and with regular numerical predicates (`Reg`) satisfies
  `Σ₁[𝒩] ∩ Reg = Σ₁[Reg]`, `Π₁[𝒩] ∩ Reg = Π₁[Reg]`, and `BΣ₁[𝒩] ∩ Reg = BΣ₁[Reg]`
  (Theorem 2 and Corollary 4).
- The `Π₁`-ceiling operator `⌈L⌉_d` satisfies all four properties of Proposition 3, with
  regularity of each ceiling numerical predicate `R_a^L` proved via the explicit nondeterministic
  automaton construction of Section 3.
- Every propositional formula over a finite variable set is equivalent to an iterated difference
  of monotone formulas (Proposition 5 / Hausdorff normal form), proved via the strict upward-closure
  descent `↑(↑X \ X) ⊂ ↑X` for nonempty `X` (Claim 6, proved in full well-founded partial-order
  generality and specialized to bit strings `Fin k → Bool`).
- Every language in `BΣ₁[𝒩]` given as an iterated difference of `Π₁` sentences can be rewritten as
  an iterated difference of the same length using only `L`-derived quantifier-free formulas
  (Section 5), immediately yielding `BΣ₁[𝒩] ∩ Reg = BΣ₁[Reg]`.
- Conjecture 1 for general `k > 0` is stated as a `Prop` predicate
  (`Papers.arxiv_2208_10480.CentralConjecture`), accompanied by its complementation remark for
  `Π_k` (`pi_conjecture_of_sigma_conjecture`), its resolution at `k = 1` (`centralConjecture_one`),
  and the Section 6 generalized conforming-formula ceiling `L̂` satisfying Properties 1–3 of
  Proposition 3 (`conformingCeiling_properties`).

## Modules & Main Results

| Module | Source section / items | Key Lean declarations (`Papers.arxiv_2208_10480.*`) |
| :--- | :--- | :--- |
| `Defs.lean` | Sections 1–2, Conjecture 1 (`main.tex:86-93`, `114-134`) | `tagWord`, `IsValidStructure`, `NumPred`, `NumPred.IsRegular`, `isNumericalLanguage_iff_exists_numPred`, `FOFormula`, `FOLang`, `SigmaLang`, `PiLang`, `BSigmaLang`, `mem_piLang_iff_compl_mem_sigmaLang`, `CentralConjecture`, `pi_conjecture_of_sigma_conjecture` |
| `Regularity.lean` | Section 1.1 (`main.tex:75`), Section 3 automaton (`main.tex:172-182`) | `isRegular_validStructureLang`, `FOFormula.isRegular_extLanguage`, `FOFormula.isRegular_language`, `foLang_reg_subset`, `sigmaLang_reg_subset`, `piLang_reg_subset`, `bSigmaLang_reg_subset`, `ceilingPred`, `isRegular_ceilingPred` |
| `Ceiling.lean` | Section 3, Proposition 3 (`main.tex:145-154`), Corollary 4 (`main.tex:184-187`) | `ceilingFormula`, `le_ceiling_closeAll`, `eq_ceiling_closeAll_of_pi1`, `ceilingFormula_mono`, `ceilingFormula_usesPreds_reg`, `isRegular_extLanguage_ceilingFormula`, `proposition_ceiling_properties`, `pi1_inter_reg_eq`, `sigma1_inter_reg_eq`, `corollary_pi1_case` |
| `NormalForm.lean` | Section 4, Proposition 5 (`main.tex:205-207`), Claim 6 (`main.tex:224-227`), Example (`main.tex:237-245`) | `IsMonotone`, `isMonotone_iff_isUpperSet`, `isMonotone_iff_exists_isNegFree`, `upperClosure_sdiff_ssubset`, `upperClosure_sdiff_ssubset_bitstring`, `IsNormalForm`, `proposition_normal_form`, `example_corrected_normal_form`, `example_printed_formula_not_equiv` |
| `MainTheorem.lean` | Section 5 (`main.tex:248-294`), Theorem 2 (`main.tex:97-102`), Section 6 (`main.tex:296-304`), Section 1.1 example (`main.tex:65-66`) | `IsDerivedLang`, `IsDerivedQF`, `exists_derived_iterDiff`, `bSigma1_inter_reg_eq`, `theorem_main`, `centralConjecture_one`, `IsConforming`, `finite_conforming_semPred`, `conformingCeiling`, `conformingCeiling_properties`, `introExample_aacbcbcc_mem`, `introExample_aacbbbcc_not_mem`, `nontrivial_pi1_reg_witness` |

## Formalization Notes

- **Section 4 Example (`main.tex:245`, `arXiv:2208.10480`):** For the 3-variable formula `φ` with
  satisfying assignments `{101, 010, 111}`, the intermediate computations in `main.tex:240-243`
  correctly find `↑φ = q ∨ (p ∧ r)`, `↑φ' = q ∧ (p ∨ r)`, and `↑φ' - φ' = p ∧ q ∧ r`. In the final
  displayed expression on `main.tex:245`, the first two monotone terms are transposed as
  `(q ∧ (p ∨ r)) - ((q ∨ (p ∧ r)) - (p ∧ q ∧ r))`, which evaluates to `false` on `101` (and `010`)
  whereas `φ` evaluates to `true`. Both the counterexample to the printed display
  (`Papers.arxiv_2208_10480.example_printed_formula_not_equiv`) and the equivalence for the
  corrected normal form `(q ∨ (p ∧ r)) - ((q ∧ (p ∨ r)) - (p ∧ q ∧ r))`
  (`Papers.arxiv_2208_10480.example_corrected_normal_form`) are proved in `NormalForm.lean`.
- **Empty word and 0-ary predicates:** Allowing `d = 0` in `Σ₁` and `Π₁` (to accommodate 0-ary
  numerical predicates as noted in Section 1.1, `main.tex:64`) is handled uniformly over all of
  `A*` including the empty word `[]`: `{[]} = ∀ x, ⊥` lies in `Π₁[Reg]` at block size `d = 1`, so
  every 0-ary `Π₁` language belongs to the boolean closure of positive-arity `Π₁` languages
  (`pi1At_zero_subset_booleanClosure_pi1PosLang`, `bSigma1Lang_eq_booleanClosure_pi1PosLang`).
