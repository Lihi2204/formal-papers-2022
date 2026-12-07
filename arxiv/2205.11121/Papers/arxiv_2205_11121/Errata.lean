module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Carette, "A normal approximation for
   joint frequency estimatation under Local Differential Privacy", arXiv:2205.11121 (v2),
   https://arxiv.org/abs/2205.11121. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11121.SBSAndPMDH
public import PaperLib.InformationTheory.DifferentialPrivacy.LocalDifferentialPrivacy.Defs

/-!
# Algebraic Witnesses and Repaired Identities for `arXiv:2205.11121v2`

This module formalizes counterexamples and repaired identities for intermediate algebraic steps in
the appendices of `arXiv:2205.11121v2` (`XTable_mathModel.tex`, lines 1--1222), complementing the
Section 2.2 and Appendix C.2 witnesses in `Papers.arxiv_2205_11121.ProtocolBridgeAndValidation`,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_11121.erratum_sbs_cov_product_identity_witness`: non-degenerate two-column
  Synchronous Bernoulli Sequence counterexample showing that Appendix B.3's stated equation
  $p_{\mathcal{J}} p_{\mathcal{J}'} =
  p_{\mathcal{J} \cup \mathcal{J}'}(1 - p_{\mathcal{J} \cap \mathcal{J}'})$
  fails (`1/9 ≠ 2/9`), whereas the true identity
  $p_{\mathcal{J}} p_{\mathcal{J}'} =
  p_{\mathcal{J} \cup \mathcal{J}'} p_{\mathcal{J} \cap \mathcal{J}'}$
  holds identically (`erratum_sbs_cov_product_identity_eq`) and combines with row-type
  inversion to yield the stated covariance formula
  $N p_{\mathcal{J} \cup \mathcal{J}'}(1 - p_{\mathcal{J} \cap \mathcal{J}'})$.
* `Papers.arxiv_2205_11121.erratum_appendix_t_var_set_diff_witness`: finite-set counterexample
  showing that Appendix C.2's intermediate assertion
  $\mathcal{J}_\cup \setminus \mathcal{S}' = \mathcal{J}_\cap \setminus \mathcal{S}'$
  requires the symmetric-difference coverage condition $\mathcal{J}_\Delta \subseteq \mathcal{S}'$
  (`erratum_appendix_t_var_set_diff_iff`), which holds inside the constrained inner sum of
  Appendix C.2 (where $\mathcal{B}_\Delta \subseteq \mathcal{S}'$), and fails for arbitrary
  $\mathcal{S}' \subseteq \mathcal{J}_\cup$ when $\mathcal{J} \neq \mathcal{J}'$.

## Source correspondence

From `XTable_mathModel.tex` (`arXiv:2205.11121v2`, compiled lines
1--1222):

* Appendix B.3, Equation at line 803: `erratum_sbs_cov_product_identity_eq` and
  `erratum_sbs_cov_product_identity_witness`.
* Appendix C.2, lines 1208--1212: `erratum_appendix_t_var_set_diff_iff` and
  `erratum_appendix_t_var_set_diff_witness`.

In Appendix B.3 (line 803), the intended independent-product factorization
$p_{\mathcal{J}} p_{\mathcal{J}'} =
p_{\mathcal{J} \cup \mathcal{J}'} p_{\mathcal{J} \cap \mathcal{J}'}$
implies
$p_{\mathcal{J} \cup \mathcal{J}'} - p_{\mathcal{J}} p_{\mathcal{J}'} =
p_{\mathcal{J} \cup \mathcal{J}'}(1 - p_{\mathcal{J} \cap \mathcal{J}'})$
in the SBS covariance derivation. In Appendix C.2 (line 1212), the set equality
$\mathcal{J}_\cup \setminus \mathcal{S}' = \mathcal{J}_\cap \setminus \mathcal{S}'$ holds if and
only if $\mathcal{J}_\Delta \subseteq \mathcal{S}'$, which is satisfied on the nonzero support of
the inner sum where $\mathcal{B}_\Delta \subseteq \mathcal{S}'$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2205_11121

/-- Correct finite-product factorization for Synchronous Bernoulli Sequence column probabilities:
`(∏ j ∈ J, p j) * (∏ j ∈ J', p j) = (∏ j ∈ J ∪ J', p j) * (∏ j ∈ J ∩ J', p j)`. -/
theorem erratum_sbs_cov_product_identity_eq {ι : Type*} [DecidableEq ι]
    (p : ι → ℝ) (J J' : Finset ι) :
    (∏ j ∈ J, p j) * (∏ j ∈ J', p j) = (∏ j ∈ J ∪ J', p j) * (∏ j ∈ J ∩ J', p j) ∧
      (∏ j ∈ J ∪ J', p j) - (∏ j ∈ J, p j) * (∏ j ∈ J', p j) =
        (∏ j ∈ J ∪ J', p j) * (1 - ∏ j ∈ J ∩ J', p j) := by
  have hprod := (Finset.prod_union_inter (f := p) (s₁ := J) (s₂ := J')).symm
  refine ⟨hprod, ?_⟩
  rw [hprod]
  ring

/-- Compiled-source erratum witness (Appendix B.3, line 803): on a non-degenerate SBS with two
columns `0, 1 : Fin 2`, genuine probabilities `p 0 = 1 / 3`, `p 1 = 1 / 2` (`0 < p i < 1`), and
`J = J' = {0}` (so `J ∪ J' = J ∩ J' = {0}`), the stated equation
`p_J * p_{J'} = p_{J ∪ J'} * (1 - p_{J ∩ J'})` evaluates to `1 / 9 ≠ 2 / 9`, while the true
factorization holds and disjoint SBS covariance vanishes. -/
theorem erratum_sbs_cov_product_identity_witness :
    let p : Fin 2 → ℝ := ![1 / 3, 1 / 2]
    let J : Finset (Fin 2) := {0}
    let J' : Finset (Fin 2) := {0}
    (∀ i, 0 < p i ∧ p i < 1) ∧
      (∏ j ∈ J, p j) * (∏ j ∈ J', p j) = (∏ j ∈ J ∪ J', p j) * (∏ j ∈ J ∩ J', p j) ∧
      (∏ j ∈ J, p j) * (∏ j ∈ J', p j) ≠
        (∏ j ∈ J ∪ J', p j) * (1 - ∏ j ∈ J ∩ J', p j) ∧
      cov[cooccCount J, cooccCount {1};
        sbsMeasure 5 (fun _ ↦ p) (fun _ i ↦ by fin_cases i <;> norm_num [p])
          (fun _ i ↦ by fin_cases i <;> norm_num [p])] = 0 := by
  intro p J J'
  have hp : ∀ i, 0 < p i ∧ p i < 1 := by
    intro i; fin_cases i <;> norm_num [p]
  have heq : (∏ j ∈ J, p j) * (∏ j ∈ J', p j) =
      (∏ j ∈ J ∪ J', p j) * (∏ j ∈ J ∩ J', p j) :=
    (erratum_sbs_cov_product_identity_eq p J J').1
  have hne : (∏ j ∈ J, p j) * (∏ j ∈ J', p j) ≠
      (∏ j ∈ J ∪ J', p j) * (1 - ∏ j ∈ J ∩ J', p j) := by
    simp only [J, J', Finset.union_idempotent, Finset.inter_self, Finset.prod_singleton]
    norm_num [p]
  have hcov : cov[cooccCount J, cooccCount {1};
      sbsMeasure 5 (fun _ ↦ p) (fun _ i ↦ by fin_cases i <;> norm_num [p])
        (fun _ i ↦ by fin_cases i <;> norm_num [p])] = 0 := by
    rw [sbs_coocc_covariance]
    have hinter : ({0} : Finset (Fin 2)) ∩ {1} = ∅ := by decide
    simp [J, hinter]
  exact ⟨hp, heq, hne, hcov⟩

/-- Exact characterization of Appendix C.2's set difference identity (line 1212):
`(J ∪ J') \ S' = (J ∩ J') \ S'` holds if and only if the symmetric difference
`(J ∪ J') \ (J ∩ J')` is contained in `S'`. -/
theorem erratum_appendix_t_var_set_diff_iff {ι : Type*} [DecidableEq ι]
    (J J' S' : Finset ι) :
    (J ∪ J') \ S' = (J ∩ J') \ S' ↔ (J ∪ J') \ (J ∩ J') ⊆ S' := by
  simp only [Finset.ext_iff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
    Finset.subset_iff]
  constructor
  · intro h x hx
    have hnot : ¬ (x ∈ J ∧ x ∈ J') := hx.2
    by_contra hxS'
    have hl : (x ∈ J ∨ x ∈ J') ∧ x ∉ S' := ⟨hx.1, hxS'⟩
    have hr := (h x).mp hl
    exact hnot hr.1
  · intro h x
    constructor
    · rintro ⟨hxU, hxS'⟩
      refine ⟨?_, hxS'⟩
      by_contra hnot
      exact hxS' (h ⟨hxU, hnot⟩)
    · rintro ⟨hxI, hxS'⟩
      exact ⟨Or.inl hxI.1, hxS'⟩

/-- Compiled-source erratum witness (Appendix C.2, line 1212): for distinct columns
`J = {0}`, `J' = {1}`, and `S' = ∅ ⊆ J ∪ J'`, the asserted equality
`(J ∪ J') \ S' = (J ∩ J') \ S'` fails (`{0, 1} ≠ ∅`). -/
theorem erratum_appendix_t_var_set_diff_witness :
    let J : Finset (Fin 2) := {0}
    let J' : Finset (Fin 2) := {1}
    let S' : Finset (Fin 2) := ∅
    S' ⊆ J ∪ J' ∧ (J ∪ J') \ S' ≠ (J ∩ J') \ S' := by
  decide

end Papers.arxiv_2205_11121

end
