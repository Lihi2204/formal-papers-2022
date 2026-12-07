# Automorphisms of Affine Veronese Surfaces (`arXiv:2210.12781`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Automorphisms of affine Veronese surfaces* by Bakhyt Aitzhanova and
Ualbai Umirbaev.

## Formalization Notes

The notes below record compiled mathematical discrepancies identified during the formalization of
Bakhyt Aitzhanova and Ualbai Umirbaev, *Automorphisms of affine Veronese surfaces*
(`arXiv:2210.12781`, `main.tex`).

### 1. Finite-order elements in $\overline{T_n}$ in the proof of Corollary 4 (`main.tex:730–731`)

- **Location**: Section 7, proof of Corollary 4 (`main.tex:730–731`, `arXiv:2210.12781v1`).
- **Compiled text**: *"Since $\overline{T_n}$ has no elements of finite order over a field of characteristic zero, any automorphism of $K[x^n, x^{n-1}y,\ldots,xy^{n-1}, y^n]$ of finite order is conjugate to an element of $\overline{\mathrm{GL}_2(K)}$."*
- **Note**: The group $\overline{T_n} = T_n / E$ (where $E = \{\varepsilon\,\mathrm{id} \mid \varepsilon^n = 1\}$) is not torsion-free over a field $K$ of characteristic zero, even under all standing assumptions of Section 7 ($n \ge 2$ and $K$ algebraically closed of characteristic zero). Any non-scalar diagonal automorphism $(\alpha x, \beta y) \in B \le T_n$ with $\alpha^m = \beta^m = 1$ ($m \ge 2$) and $\alpha \neq \beta$ has finite order dividing $m$ in $T_n$ and does not lie in $E$, so its coset in $\overline{T_n}$ has nontrivial finite order. In particular, the involution $\tau = (x, -y) \in T_n$ satisfies $\tau^2 = \mathrm{id} \in E$, whereas $\tau \notin E$ because $1 \neq -1$ in characteristic zero, giving an element of exact order $2$ in $\overline{T_n}$ for every $n \ge 1$ (including all $n \ge 2$ and $K = \mathbb{C}$).
- **Lean counterexample**: `Papers.arxiv_2210_12781.counterexample_quotientTriangular_finOrder` in [`FiniteOrderLinearization.lean`](Papers/arxiv_2210_12781/FiniteOrderLinearization.lean) constructs $\tau = (X_0, -X_1)$ for arbitrary `n : ℕ` and `[Field K] [CharZero K]` and verifies `τ ∈ nGradedTriangularSubgroup n K`, `QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) τ ≠ 1`, and `(QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) τ) ^ 2 = 1`.
- **Preservation of Corollary 4 & repaired proof**: The statement of Corollary 4 remains true. Suppose $\tau = (\alpha x + f(y), \beta y) \in T_n$ has finite order modulo $E$, so $\tau^k = \varepsilon\,\mathrm{id} \in E$ for some $k \ge 1$. For every $m \ge 1$ with $m \equiv 1 \pmod n$ occurring in $f(y) = \sum c_m y^m$, we must have $\alpha \neq \beta^m$: otherwise the coefficient of $y^m$ in $\tau^k(x)$ would be $k \alpha^{k-1} c_m \neq 0$ (as $\mathrm{char}\,K = 0$ and $\alpha \neq 0$), contradicting $\tau^k(x) = \varepsilon x$. Eliminating the top-degree term of $f(y)$ via conjugation by $(x + c_m(\alpha - \beta^m)^{-1} y^m, y) \in T_n$ inductively conjugates $\tau$ inside $T_n$ into the Borel subgroup $B = \mathrm{GL}_2(K) \cap T_n$ (`exists_conj_triangular_mem_borel_of_pow_mem_scalarRoots`). Combining this with Bass–Serre ellipticity on the tree of $\overline{\mathrm{GL}_2(K)} *_{\overline{B}} \overline{T_n}$ yields `isLinearizable_of_isOfFinOrder`.

## Source & Attribution

- **Title**: *Automorphisms of affine Veronese surfaces*
- **Author(s)**: Bakhyt Aitzhanova, Ualbai Umirbaev
- **Copyright**: Copyright © 2022 Bakhyt Aitzhanova, Ualbai Umirbaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12781 (`arXiv:2210.12781v1`, submitted 2022-10-23); arXiv math.AC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2210_12781` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) without extra axioms or external axiomatized theorems.

- **Covered scope**: Sections 2–7 of `main.tex` — all numbered lemmas (Lemmas 1–5), propositions (Propositions 1–2), theorems (Theorems 1–2), and corollaries (Corollaries 1–4), together with non-vacuity and sharpness witnesses.
- **Note on Section 7, Corollary 4 proof**: The intermediate claim in `main.tex:730–731` that $\overline{T_n}$ has no elements of finite order in characteristic zero is false (`(X_0, -X_1)` has exact order $2$ in $\overline{T_n}$). The conclusion of Corollary 4 remains true and is proved directly by conjugating finite-order elements of $\overline{T_n}$ into $\overline{B} \le \overline{\mathrm{GL}_2(K)}$; see `## Formalization Notes`.
- **Note on generalized hypotheses**: Lemma 4 (`mem_nGradedPiece_of_pow_mem_zero`), Lemma 1 (`veroneseQuotientBasis`), and Proposition 1 (`veroneseQuotientAlgEquiv`) are proved at sharper generality (`1 ≤ n`, and `(n : K) ≠ 0` for Lemma 4), automatically satisfied under the paper's standing `2 ≤ n` and characteristic-zero hypotheses.

## Module Map

| Module | Sections / Statements | Main Declarations |
|:--- |:--- |:--- |
| [CoordinateRing.lean](Papers/arxiv_2210_12781/CoordinateRing.lean) | Sec. 2–3 (Lemma 1, Proposition 1) | `veroneseIdeal`, `veroneseQuotientBasis`, `veroneseSubalgebra`, `veroneseQuotientAlgEquiv`, `nGradedPiece`, `nGradedSubgroup`, `nGradedTameSubgroup`, `veroneseAutHom`, `IsNGradedDerivation`, `restrictVeroneseDerivation` |
| [DerivationExtension.lean](Papers/arxiv_2210_12781/DerivationExtension.lean) | Sec. 4 (Lemmas 2–3) | `existsUnique_nGradedDerivation_restrict_eq`, `extendVeroneseDerivation`, `isLocallyNilpotent_extendVeroneseDerivation` |
| [WeightGrading.lean](Papers/arxiv_2210_12781/WeightGrading.lean) | Sec. 5 (defs & weights) | `IsTriangularPlaneDerivation`, `IsTriangulablePlaneDerivation`, `weightDeg`, `weightPiece`, `derivationSupp`, `weightHomogDerivation`, `isLocallyNilpotent_top_weightHomogDerivation`, `posWeight_homog_lnd_structure` |
| [DerivationTriangulation.lean](Papers/arxiv_2210_12781/DerivationTriangulation.lean) | Sec. 5 (Proposition 2) | `exists_nGradedTame_conjAlgEquiv_eq_symm`, `exists_nGradedTame_conjAlgEquiv_eq`, `IsTriangulablePlaneDerivation.of_isLocallyNilpotent_isNGraded` |
| [RootGrading.lean](Papers/arxiv_2210_12781/RootGrading.lean) | Sec. 6 (Lemma 4) | `mem_nGradedPiece_of_pow_mem_zero`, `counterexample_pow_mem_zero_charTwo`, `counterexample_pow_mem_zero_degZero` |
| [VeroneseFactorization.lean](Papers/arxiv_2210_12781/VeroneseFactorization.lean) | Sec. 6 (UFD lemmas) | `veroneseGenElem`, `exists_factor_chain_of_pow_eq`, `isUnit_of_veroneseGen_eq_mul`, `exists_linear_X_zero_of_veroneseGen_eq`, `exists_scalar_X_one_of_veroneseGen_eq` |
| [AutomorphismLifting.lean](Papers/arxiv_2210_12781/AutomorphismLifting.lean) | Sec. 6 (Theorem 1) | `exists_nGradedTame_veroneseAutHom_eq`, `veroneseAutHom_surjective` |
| [NGradedSubgroups.lean](Papers/arxiv_2210_12781/NGradedSubgroups.lean) | Sec. 7 (Lemma 5, Corollary 1) | `nGradedLinearSubgroup`, `nGradedTriangularSubgroup`, `nGradedBorelSubgroup`, `nGradedSubgroup_eq_closure_linear_union_shearings`, `nGradedTameSubgroup_eq_top` |
| [AmalgamatedPresentation.lean](Papers/arxiv_2210_12781/AmalgamatedPresentation.lean) | Sec. 7 (Corollaries 2–3, Theorem 2) | `nGradedSubgroupEquivPushoutI`, `nGradedScalarRootsSubgroup`, `ker_veroneseAutHom_eq_nGradedScalarRootsSubgroup`, `nGradedSubgroupQuotientEquivVeroneseAut`, `veroneseAutEquivPushoutI` |
| [FiniteOrderLinearization.lean](Papers/arxiv_2210_12781/FiniteOrderLinearization.lean) | Sec. 7 (Corollary 4) | `IsLinearVeroneseAut`, `IsLinearizableVeroneseAut`, `exists_conj_triangular_mem_borel_of_pow_mem_scalarRoots`, `isLinearizable_of_isOfFinOrder`, `counterexample_quotientTriangular_finOrder` |

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2210_12781
```
