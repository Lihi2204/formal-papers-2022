# Formalization of `arXiv:2208.13052v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On highly equivalent non-isomorphic countable models of arithmetic and set theory*
- **Author(s)**: Tapani Hyttinen, Jouko Väänänen
- **Copyright**: Copyright © 2022 Tapani Hyttinen, Jouko Väänänen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.13052 (`arXiv:2208.13052`); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Tapani Hyttinen and Jouko Väänänen, *"On highly equivalent non-isomorphic countable models of arithmetic and set theory"* (`arXiv:2208.13052v1`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All results in the paper — including Proposition 1 (Karp's back-and-forth characterization), the quantifier-rank $\omega + 1$ characteristic sentence for $\mathbb{N}$ among models of $\mathrm{PA}$, Theorem 2 (Shelah's end-extension theorem under assumptions `A1`–`A3`), Theorem 3 (arbitrarily high countable $L_{\infty\omega}$-equivalence of non-isomorphic countable models of any countable theory satisfying `A1`–`A3`, via Claims A, B, and C), Corollary 4 (unbounded Scott heights of countable models of $\mathrm{PA}$ in $\omega_1$), Theorem 5 (the corresponding result for $\mathrm{ZFC}$, via Claim D and derived models), and Corollary 6 (unbounded Scott heights of countable models of $\mathrm{ZFC}$ in $\omega_1$) — are proved directly in Lean 4 without external axioms.

For Theorem 5 ($\mathrm{ZFC}$), we formalize both the general parameterized construction (`zfc_highly_equiv_non_isomorphic_of_wellOrder`, taking any nonempty model $M \models \mathrm{ZFC}$ equipped with a definable well-ordering $r$) and the unconditional specialization (`zfc_highly_equiv_non_isomorphic`), since in Lean's ambient type theory the constructible class inside `ZFSet` already provides a countable model of `FirstOrder.SetTheory.ZFC.zfcTheory` with a definable well-ordering (`FirstOrder.SetTheory.exists_countable_zfc_model_with_wellOrder`).

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2208_13052/Defs.lean` | `InfEquivLt`, `InfEquivLe`, `InfEquivWLt`, `InfEquivWLe`, `TupleInfEquivLt`, `TupleInfEquivLe`, `SelfStabilizesInfLe`, `scottHeightGeneral`, Shelah's axioms `A1`–`A3` (`IsShelahTheory`), canonical definable Skolem hulls (`skolemHull`, `skolemTermGraphFormula`), and `peanoTheory_isShelahTheory` |
| `Papers/arxiv_2208_13052/KarpBackAndForth.lean` | Karp's characterization (`infEquivLe_iff_exists_isFiniteBackAndForthSeq`, `infEquivLt_limit_iff_exists_isFiniteBackAndForthSeq`, plus countable $L_{\omega_1\omega}$ specializations), `natCharacteristicSentence` (`qrank = ω + 1`), stabilization propagation, Barwise–Scott rigidity (`nonempty_equiv_of_infEquivLt_scottHeightGeneral_add_omega`, `lt_scottHeightGeneral_of_infEquivLt_add_omega`), and counterexamples documenting the `< α` vs `≤ α` discrepancy |
| `Papers/arxiv_2208_13052/ShelahEndExtension.lean` | Full proof of Shelah's end-extension theorem: bounded collection (`shelah_bounded_collection`), shell ordering (`shellLt`), parameter-free stabilization operator (`stabilizeFormula`), Shelah's 0-type (`shelahType`) and defining schema (`psiSchema`), uniqueness (`unique_realize_shelahType`), existence of countable elementary end extensions (`exists_countable_elementary_end_extension_realizing_shelahType`), and almost minimality (`shelah_almost_minimal`) |
| `Papers/arxiv_2208_13052/MainTheorem.lean` | Compactness-built transfinite elementary end-extension towers (`ShelahTower`, `exists_shelahTower`), Claims A, B, and C (`claimB_realize_iff`, `claimAHullEquiv`, `claimA_hullEquiv_unique`), Theorem 3 (`shelah_main_theorem`, `shelah_main_theorem_strict`), and Corollary 4 (`pa_scottHeight_unbounded`) |
| `Papers/arxiv_2208_13052/ZfcTheorem.lean` | Skolem and Morleyized languages (`zfcSkolemLang`, `zfcMorleyLang`), internal-$\omega$ structure (`ZfcOmegaStar`, `zfcMorleyTheory_isShelahTheory`), derived models (`ZfcDerived`), Claim D (`claimD_realize_iff`), $\omega^{\mathfrak{A}} = \mathrm{ran}(j_{\mathfrak{A}})$ (`mem_range_jDerived_iff_isNat`), back-and-forth transfer (`derived_infEquivLe_of_star`), non-isomorphism reflection (`isEmpty_equiv_derived_of_isEmpty_equiv_star`), Theorem 5 (`zfc_highly_equiv_non_isomorphic_of_wellOrder`, `zfc_highly_equiv_non_isomorphic`, `zfc_highly_equiv_non_isomorphic_strict`), and Corollary 6 (`zfc_scottHeight_unbounded`) |

## Result Correspondence

| Source (`main.tex`) | Lean Declaration (`Papers.arxiv_2208_13052`) |
| --- | --- |
| Standard-model sentence of rank $\omega + 1$ (lines 78–80) | `natCharacteristicSentence`, `qrank_natCharacteristicSentence`, `nonempty_equiv_nat_of_realize_natCharacteristicSentence`, `infEquivLe_omega_add_one_nat_iff_isomorphic` |
| Proposition 1 (lines 84–92) | `infEquivLe_iff_exists_isFiniteBackAndForthSeq`, `infEquivLt_limit_iff_exists_isFiniteBackAndForthSeq` (see Formalization Notes) |
| Theorem 2 (lines 117–130) | `shelahType`, `psiSchema`, `psiSchema_consistent_type`, `unique_realize_shelahType`, `exists_countable_elementary_end_extension_realizing_shelahType`, `shelah_almost_minimal` |
| Claim A & Claim B (lines 154–181) | `claimB_realize_iff`, `claimAHullEquiv`, `claimA_hullEquiv_base`, `claimA_hullEquiv_gen`, `claimA_hullEquiv_unique` |
| Claim C & Theorem 3 (lines 138–198) | `shelah_main_theorem`, `shelah_main_theorem_strict` |
| Scott height & Barwise–Scott rigidity (lines 202–206) | `scottHeightGeneral`, `scottHeightGeneral_lt_omega_one`, `nonempty_equiv_of_infEquivLt_scottHeightGeneral_add_omega`, `lt_scottHeightGeneral_of_infEquivLt_add_omega` (see Formalization Notes) |
| Corollary 4 ($\mathrm{PA}$ Scott heights, lines 207–213) | `pa_scottHeight_unbounded` |
| Claim D (lines 259–266) | `claimD_realize_iff`, `claimD_realize_same_iff` |
| Theorem 5 (lines 216–326) | `zfc_highly_equiv_non_isomorphic_of_wellOrder`, `zfc_highly_equiv_non_isomorphic`, `zfc_highly_equiv_non_isomorphic_strict` |
| Corollary 6 ($\mathrm{ZFC}$ Scott heights, lines 328–330) | `zfc_scottHeight_unbounded` |

## Formalization Notes

### Strict (`< α`) vs. Non-Strict (`≤ α`) Quantifier Rank in Proposition 1 and Scott Height

#### Source Location
- `main.tex` (`arXiv:2208.13052v1`), lines 75–76 (definition of $\mathfrak{A} \equiv^\alpha_{\infty\omega} \mathfrak{B}$ as agreement on $L_{\infty\omega}$-sentences of quantifier rank $< \alpha$),
- `main.tex` (`arXiv:2208.13052v1`), lines 84–92 (Proposition 1: $\mathfrak{A} \equiv^\alpha_{\infty\omega} \mathfrak{B}$ iff there exists a back-and-forth sequence $(P_\beta)_{\beta \le \alpha}$),
- `main.tex` (`arXiv:2208.13052v1`), lines 204–206 (definition of Scott height $\mathrm{Sh}(\mathfrak{A})$ as the smallest $\alpha$ such that $(\mathfrak{A}, \vec{a}) \equiv_\alpha (\mathfrak{A}, \vec{b}) \implies (\mathfrak{A}, \vec{a}) \equiv_{\alpha+1} (\mathfrak{A}, \vec{b})$).

#### Mathematical Discrepancy
1. **Proposition 1 at non-limit ordinals**: A back-and-forth sequence $(P_\beta)_{\beta \le \alpha}$ with $\emptyset \neq P_\alpha \subseteq \dots \subseteq P_0 \subseteq \mathrm{Part}(\mathfrak{A}, \mathfrak{B})$ characterizes agreement on $L_{\infty\omega}$-sentences of quantifier rank **$\le \alpha$** (`InfEquivWLe`), not strictly **$< \alpha$** (`InfEquivWLt`). At limit ordinals the two notions coincide (`infEquivWLt_limit_iff_infEquivWLe`), whereas at every non-limit ordinal $\alpha$ (including $\alpha = 0, 1, 2$), strict-rank equivalence `< α` holds strictly more broadly than the existence of $(P_\beta)_{\beta \le \alpha}$:
   - At $\alpha = 0$: two structures on `Unit` differing on a $0$-ary relation satisfy `InfEquivWLt` at $0$ vacuously (no sentence has rank $< 0$), yet admit no nonempty $P_0 \subseteq \mathrm{Part}(\mathfrak{A}, \mathfrak{B})$.
   - At $\alpha = 1$: two nonempty structures on `Unit` in a purely relational language with one unary relation symbol $P$ (interpreted as `True` vs. `False`) satisfy `InfEquivWLt` at $1$ (with no constants or $0$-ary relations, every quantifier-free sentence has the same truth value in both), yet admit no depth-$1$ back-and-forth sequence.
   - At $\alpha = 2$: `Fin 1` and `Fin 2` in the empty language satisfy `InfEquivWLt` at $2$ (they agree on all sentences of quantifier rank $\le 1$), yet admit no depth-$2$ back-and-forth sequence.
2. **Scott height collapse under strict rank `< α`**: If tuple equivalence $\equiv_\alpha$ is interpreted using strict rank `< α` (`TupleInfEquivLt`), then for every limit ordinal $\alpha$ (in particular $\alpha = \omega$), agreement on formulas of rank $< \alpha + 1$ (i.e., $\le \alpha$) is automatically equivalent to agreement on formulas of rank $< \alpha$, because `iSup`/`iInf` and Boolean connectives do not strictly raise quantifier rank past a limit ordinal. Consequently, every structure $\mathfrak{A}$ would stabilize at $\alpha = \omega$, forcing $\mathrm{Sh}(\mathfrak{A}) \le \omega$ and contradicting Corollaries 4 and 6 (which state that Scott heights of countable models of $\mathrm{PA}$ and $\mathrm{ZFC}$ are unbounded in $\omega_1$).

#### Formalized Counterexamples and Sharp Repairs
All counterexamples and repaired theorems are formalized in `Papers/arxiv_2208_13052/KarpBackAndForth.lean` and `Papers/arxiv_2208_13052/Defs.lean`:

- **Counterexamples**:
  - `Papers.arxiv_2208_13052.exists_infEquivLt_zero_not_exists_isFiniteBackAndForthSeq` ($\alpha = 0$),
  - `Papers.arxiv_2208_13052.exists_infEquivLt_one_not_exists_isFiniteBackAndForthSeq` ($\alpha = 1$),
  - `Papers.arxiv_2208_13052.infEquivLt_two_fin1_fin2_not_exists_isFiniteBackAndForthSeq` ($\alpha = 2$),
  - `Papers.arxiv_2208_13052.tupleInfEquivLt_limit_add_one_iff` (collapse of `< α` tuple equivalence at every limit ordinal $\alpha$).
- **Repairs**:
  - Exact-rank Karp characterization for all ordinals $\alpha$: `Papers.arxiv_2208_13052.infEquivLe_iff_exists_isFiniteBackAndForthSeq`.
  - Strict-rank Karp characterization at limit ordinals $\alpha$: `Papers.arxiv_2208_13052.infEquivLt_limit_iff_exists_isFiniteBackAndForthSeq`.
  - Exact-rank Scott height (`scottHeightGeneral` via `SelfStabilizesInfLe` on `TupleInfEquivLe`), for which Barwise–Scott rigidity (`nonempty_equiv_of_infEquivLt_scottHeightGeneral_add_omega`) and unboundedness in $\omega_1$ for $\mathrm{PA}$ (`pa_scottHeight_unbounded`) and $\mathrm{ZFC}$ (`zfc_scottHeight_unbounded`) all hold.
  - Because `InfEquivWLe` implies `InfEquivWLt` (`InfEquivWLe.toInfEquivWLt`), Theorems 3 and 5 are proved in both exact-rank (`shelah_main_theorem`, `zfc_highly_equiv_non_isomorphic`) and strict-rank (`shelah_main_theorem_strict`, `zfc_highly_equiv_non_isomorphic_strict`) forms.

### Full $L_{\infty\omega}$-Equivalence Encoding

- Full $L_{\infty\omega}$-equivalence between structures `M : Type w` and `N : Type w'` is formalized by `InfEquivWLe` (rank $\le \alpha$) and `InfEquivWLt` (rank $< \alpha$), quantifying over all branching carriers `κ : Type (max w w')`. Because `M ⊕ N : Type (max w w')` codes `N` (via `TauCeti.IndexCoding.sumInr`), `InfEquivWLe.infEquivLe` and `InfEquivWLt.infEquivLt` propagate agreement to every branching carrier `μ : Type uμ` in every universe.
- Proposition 1 (`infEquivLe_iff_exists_isFiniteBackAndForthSeq` and `infEquivLt_limit_iff_exists_isFiniteBackAndForthSeq`), Theorems 3 and 5 (`shelah_main_theorem`, `shelah_main_theorem_strict`, `zfc_highly_equiv_non_isomorphic*`), and Corollaries 4 and 6 (`pa_scottHeight_unbounded`, `zfc_scottHeight_unbounded`) are all stated for full $L_{\infty\omega}$-equivalence, with Proposition 1 holding for arbitrary structures `M` and `N` without any countability hypothesis (alongside countable $L_{\omega_1\omega}$ specializations `infEquivLe_nat_iff_exists_isFiniteBackAndForthSeq` and `infEquivLt_nat_limit_iff_exists_isFiniteBackAndForthSeq`).
