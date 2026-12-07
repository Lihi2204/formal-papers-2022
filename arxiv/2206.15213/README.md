# Levi-type Schur-Sergeev duality for general linear super groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Levi-type Schur-Sergeev duality for general linear super groups*
- **Author(s)**: Di Wang
- **Copyright**: Copyright © 2022 Di Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.15213 (`arXiv:2206.15213v1`); DOI: https://doi.org/10.1142/s0219498823502328; Journal of Algebra and Its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, and theorem in the compiled paper `arXiv:2206.15213` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms. Both parity cases of the homogeneous enhanced vector $v$ ($\bar{v} = \bar{0}$ and $\bar{v} = \bar{1}$) are treated uniformly via a Boolean parity parameter `vOdd : Bool`. The main results are proved over an arbitrary commutative ring `R` (assuming `[Invertible (2 : R)]` for the first centralizer theorem, which holds in particular for every field of characteristic $\neq 2$, and without any invertibility hypothesis on `2` for the second centralizer theorem when $r \le m + n$).

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2206_15213` and are exported through `Papers/arxiv_2206_15213.lean`.

| Paper section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2.1–2.2 Defs. 2.1–2.2 ($\mathrm{GL}(m\mid n)$, $\tilde{G} = \mathrm{GL}(m\mid n) \times \mathbf{G}_m$) | `Papers/arxiv_2206_15213/EnhancedSupergroup.lean` | `glSupergroupFunctor`, `tildeGFunctor`, `tildeGEmbedEvenNatTrans`, `tildeGEmbedOddNatTrans`, `tildeGAction`, `tildeGMulAction` |
| §2.4 Enhanced tensor space decomposition $\underline{V}^{\otimes r} = \bigoplus_l \underline{V}_l^{\otimes r} = \bigoplus_I \underline{V}_I^{\otimes r}$ | `Papers/arxiv_2206_15213/EnhancedSupergroup.lean` | `enhSubspaceI`, `enhSubspaceL`, `isInternal_enhSubspaceI`, `isInternal_enhSubspaceL`, `enhSubspaceIEquiv`, `enhSubspacePrefixEquiv`, `enhSubspaceIProj`, `enhSubspaceLProj` |
| §2.5.1 & §2.6 Lemma 2.3 (`Lemma5.1`), Theorem 2.6 (`theorem5.2`) | `Papers/arxiv_2206_15213/EnhancedSchur.lean` | `stdTensorRep_injective`, `stdTensorRep_xi`, `stdXi_mul_xi`, `stdSchurEquivSymGroupCentralizer`, `stdSymGroupEquivSchurCentralizer` |
| §2.5.2 Enhanced coalgebra $A'(m\mid n, r)$, Schur superalgebra $S'(m\mid n, r)$, Prop. 2.4 (`pro4.2`), Lemma 2.5 (`LLe`) | `Papers/arxiv_2206_15213/EnhancedSchur.lean` | `EnhancedCoalgebra`, `EnhancedSchurSuperalgebra`, `embedLevel`, `embedAmbient`, `enhTensorRep`, `enhTensorRep_xiEnh_apply_enhBasisVec`, `enhTensorRep_xiEnh_apply_prefix`, `enhTensorRep_injective`, `enhTensorRep_xiEnh`, `enhTensorRep_xiZero`, `xiEnh_mul_xiEnh` |
| §3.1–3.2 Defs. 3.1–3.2 ($\underline{\mathcal{H}}_r^l$, $\underline{\mathcal{H}}_r$), Lemma 3.3(1),(3) (`l1`), $D(m\mid n, r)$, $D(m\mid n, r)_l$ | `Papers/arxiv_2206_15213/WeakDoubleHecke.lean` | `WeakDDHeckeLevel`, `WeakDDHecke`, `enhXOp`, `weakDDHeckeLevelRep`, `weakDDHeckeRep`, `weakDDHeckeImage`, `weakDDHeckeLevelImage`, `enhSubspaceIProj_mem_weakDDHeckeImage`, `weakDDHeckeImage_eq_sum_extLevelEnd` |
| §3.2 Lemma 3.3(2) (`l1`), §4 Prop. 4.1 (`l5`), Theorem 4.2 (`l4`) | `Papers/arxiv_2206_15213/LeviDuality.lean` | `enhTensorRepLevel_commute_weakDDHeckeLevelRep`, `stdSchur_action_nondegenerate_enhSubspaceL`, `stdSchurLevelRep_injective`, `enhancedSchurEquivWeakDDHeckeCentralizer`, `centralizer_enhTensorRepLevel_eq_weakDDHeckeLevelImage`, `centralizer_enhTensorRep_eq_weakDDHeckeImage`, `centralizerEnhTensorRepEquivWeakDDHeckeImage`, `leviSchurSergeevDuality`, `exists_nontrivial_leviSchurSergeevDuality` |

Shared reusable Schur-superalgebra tensor representation and super Schur--Weyl duality theory (Brundan--Kujawa, *J. Algebraic Combin.* **18** (2003), Lemma 5.1, Theorem 5.2, and Remark 5.8(iii)) is developed in:

- `PaperLib/RepresentationTheory/SchurSuperalgebra/TensorRepresentation.lean`
- `PaperLib/RepresentationTheory/SchurSuperalgebra/SchurSergeevDuality.lean`
