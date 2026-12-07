# Formalization of arXiv:2208.06511 — *An elementary result on infinite and finite direct sums of modules*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: George M. Bergman, *An elementary result on infinite and finite direct sums of modules* ([arXiv:2208.06511](https://arxiv.org/abs/2208.06511); published in *Journal of Algebra*, DOI: `10.1016/j.jalgebra.2023.05.017`)
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv_2208_06511.lean` (`Papers.arxiv_2208_06511`)
- **Shared `PaperLib` Foundations**:
  - `PaperLib.RingTheory.Finiteness.DuallySlender`
  - `PaperLib.RingTheory.Finiteness.Cogenerated`
  - `PaperLib.GroupTheory.Structure.RestrictedProduct`
- **Status**: `0` errors, `0` warnings, `0` `sorry`s; all paper declarations live strictly inside `namespace Papers.arxiv_2208_06511`.

## Source & Attribution

- **Title**: *An elementary result on infinite and finite direct sums of modules*
- **Author(s)**: George M. Bergman
- **Copyright**: Copyright © 2022 George M. Bergman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06511 (`arXiv:2208.06511v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architectural Overview

1. **Shared `PaperLib` Foundations**:
   - **Dually slender (small) modules (`PaperLib.RingTheory.Finiteness.DuallySlender`)**: `Module.IsDuallySlender` with universe-lifted finite-support maps (`exists_finset_of_directSum`), equivalence with the absence of strictly increasing $\omega$-chains with supremum $\top$ (`isDuallySlender_iff_not_strictMono_iSup_eq_top`), independent-sum localization (`le_biSup_of_iSupIndep`), finite-generation sufficiency (`Module.Finite.isDuallySlender`), closure under surjections/equivalences/finite products, and nontrivial witnesses (`ℤ` vs `ℚ` over `ℤ` and `⨁ _ : ℕ, R`).
   - **Finitely cogenerated modules (`PaperLib.RingTheory.Finiteness.Cogenerated`)**: `Module.IsFinitelyCogenerated` with indexed infimum characterizations, Artinian sufficiency, exact-sequence and finite-product closure over rings, finite-subproduct projection embeddings (`LinearMap.exists_finset_pi_comp_injective`), and witnesses (`ℚ`, `ℤ`, `ℕ → R`, `⨁ _ : ℕ, R`).
   - **Purely algebraic restricted direct products (`PaperLib.GroupTheory.Structure.RestrictedProduct`)**: `RestrictedProduct.noncommCoprod` and `noncommCoprodEquiv`, canonical coordinate summands (`summand`, `iSupIndep_summand`, `iSup_summand_eq_top`), finite-index collapse (`equivPiOfFinite`), predicate splitting (`subprodMulEquiv`), internal subgroup recognition (`Subgroup.coeRestrictedHom`, `Subgroup.restrictedMulEquiv`), finitely generated join localization (`Subgroup.exists_finset_le_biSup_of_fg`), and non-abelian `Equiv.Perm (Fin 3)` witnesses.
2. **Main Results, Nazemian's Question & Dually Slender Generalization (`Papers/arxiv_2208_06511/Main.lean`)**:
   - Lemma 1.1 (`L.oplus`), Nielsen–Medina-Bárcenas's four-term decomposition Proposition 1.2 (`P.4term`) with a non-degenerate witness on `Fin 3 → ℤ` where `¬ X ≤ V`, internal and external Theorem 1.3 (`T.main`, `d.M`, `d.fin_sums`, `d.inf_sums`, `d.fin_sums_iso`) with zero finiteness assumption on `C_i` (generalized to dually slender `A`, `B`, `D_j` per Section 3.2, with a 1-to-1 recall of the $\omega$-chain characterization and an infinite-index non-finitely-generated `C_i` witness), and the affirmative resolution of Nazemian's question (Section 2).
3. **Section 3 Extensions, Counterexamples & Open Questions**:
   - **Parity counterexample (`Papers/arxiv_2208_06511/Counterexample.lean`)**: over any field `k`, infinite direct sums `(Fin a → k) × ⨁ _ : ℕ, (Fin 2 → k)` and `(Fin b → k) × ⨁ _ : ℕ, (Fin 2 → k)` are isomorphic while no finite direct sum of original summands matches when `a % 2 ≠ b % 2` (both externally and internally), contrasted with explicit 1-dimensional direct-summand `Y` witnesses.
   - **Torsion-free finite-rank generalization (`Papers/arxiv_2208_06511/TorsionFree.lean`)**: proved over any domain `[Ring R] [IsDomain R]` (generalizing commutative integral domains and torsion-free abelian groups) via an elementary greedy extraction of an infinite linearly independent sequence, separated from dually slender modules by `ℚ` over `ℤ` (`Module.rank ℤ ℚ = 1 < ℵ₀`, `¬ Module.IsDuallySlender ℤ ℚ`) and sharpened by `⨁ _ : ℕ, ZMod 2`.
   - **Direct products & Question `Q.prod` (`Papers/arxiv_2208_06511/DirectProduct.lean`)**: 1-to-1 recall of finite-subproduct projection embeddings, Bergman's three-step embedding chain (`d.inf_prods` → `d.prod_chain`) for finitely cogenerated `A`, `B`, `D_j`, explicit computable and universal non-commutativity obstructions (lines 455–459), 1-dimensional failure of finite generation in `ℕ → k` over any division ring `k`, the formal open question `Papers.arxiv_2208_06511.DirectProductQuestion`, and its unconditional affirmative resolution over every division ring.
   - **Not-necessarily-abelian groups (`Papers/arxiv_2208_06511/NonAbelian.lean`)**: `Papers.arxiv_2208_06511.IsDirectProduct`, non-abelian analogues of Lemma 1.1, Proposition 1.2, Theorem 1.3, and the external restricted direct-product corollary (`Papers.arxiv_2208_06511.exists_finset_directFactor_mulEquiv_of_fg`) with `Equiv.Perm (Fin 3)` witnesses.

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2208.06511`) | Primary Lean Module(s) | Key Declarations (`Papers.arxiv_2208_06511.*`) |
|:--- |:--- |:--- |
| Lemma 1.1 | `Main.lean` | `disjoint_and_sup_inf_eq_of_le`, `disjoint_and_sup_inf_eq_of_isCompl` |
| Prop. 1.2 | `Main.lean` | `inf_sup_eq_sup_inf_inf`, `fourTerm_directSum_decomp`, `fourTerm_directSum_decomp_of_isCompl`, `exists_fourTerm_directSum_decomp_not_le` |
| Theorem 1.3 | `Main.lean` | `isInternal_option_iff`, `exists_finset_directSummand_of_fg`, `exists_finset_directSummand_of_isInternal_fg` |
| External Corollary | `Main.lean` | `exists_finset_directSummand_linearEquiv_of_finite`, `exists_finset_directSummand_non_fg_summand_witness` |
| Sec. 2 Nazemian's Question | `Main.lean` | `exists_fin_power_linearEquiv_of_directSum_nat`, `exists_fin_power_linearEquiv_of_directSum_nat_witness` |
| Sec. 3.1 Parity Counterexample (, lines 328–352) | `Counterexample.lean` | `countable_even_odd_linearEquiv`, `not_linearEquiv_finite_original_summands`, `not_linearEquiv_finite_original_summands_symm`, `exists_internal_directSum_no_finite_original_summand_eq`, `exists_directSummand_linearEquiv_odd_even`, `exists_directSummand_linearEquiv_one_two` |
| Sec. 3.2 Dually Slender (, , lines 353–386) | `Main.lean`, `PaperLib.RingTheory.Finiteness.DuallySlender` | `isDuallySlender_iff_not_strictMono_iSup_eq_top`, `exists_finset_directSummand_explicit_of_isDuallySlender`, `exists_finset_directSummand_of_isDuallySlender`, `exists_finset_directSummand_linearEquiv_of_isDuallySlender` |
| Sec. 3.3 Torsion-Free Finite Rank (, lines 387–405) | `TorsionFree.lean` | `exists_finset_le_biSup_of_rank_lt_aleph0`, `exists_finset_le_sup_biSup_of_rank_lt_aleph0`, `exists_finset_directSummand_of_torsionFree_rank_lt_aleph0`, `exists_finset_directSummand_linearEquiv_of_torsionFree_rank_lt_aleph0`, `exists_finset_directSummand_addSubgroup_of_torsionFree_rank_lt_aleph0`, `exists_finset_directSummand_addEquiv_of_torsionFree_rank_lt_aleph0` |
| Sec. 3.4 Direct Products (, , , lines 406–475) | `DirectProduct.lean`, `PaperLib.RingTheory.Finiteness.Cogenerated` | `exists_finset_pi_comp_injective`, `exists_finset_prod_pi_comp_injective`, `exists_finset_chain_injective_of_prod_pi_equiv`, `exists_prod_pi_equiv_chain_ne_inl`, `exists_prod_pi_equiv_forall_finset_chain_ne`, `exists_one_dim_submodule_not_le_finite_pi`, `DirectProductFiniteSummandProp`, `DirectProductQuestion`, `finite_of_isFinitelyCogenerated_divisionRing`, `directProductFiniteSummandProp_of_divisionRing` |
| Sec. 3.5 Non-Abelian Groups (, lines 476–494) | `NonAbelian.lean`, `PaperLib.GroupTheory.Structure.RestrictedProduct` | `IsDirectProduct`, `IsDirectProduct.mulEquiv`, `isDirectProduct_inf_of_le`, `fourTerm_directProduct_decomp`, `exists_finset_directFactor_of_fg`, `IsDirectProduct.restrictedMulEquivProd`, `exists_finset_directFactor_mulEquiv_of_fg` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2208_06511.lean` | 126 |
| `Papers/arxiv_2208_06511/Main.lean` | 925 |
| `Papers/arxiv_2208_06511/Counterexample.lean` | 447 |
| `Papers/arxiv_2208_06511/TorsionFree.lean` | 943 |
| `Papers/arxiv_2208_06511/DirectProduct.lean` | 850 |
| `Papers/arxiv_2208_06511/NonAbelian.lean` | 900 |
| **Total (`Papers/arxiv_2208_06511/`)** | **4,191** |
