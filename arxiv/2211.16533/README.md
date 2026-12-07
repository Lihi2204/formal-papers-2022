# Variations on the Choi–Jamiołkowski Isomorphism (`arXiv:2211.16533v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All declarations in `Papers/arxiv_2211_16533/` formalize the compiled source
`main.tex` (`arXiv:2211.16533v1`, Markus Frembs and Eric G.
Cavalcanti, *Variations on the Choi-Jamiolkowski isomorphism*, DOI `10.1088/1751-8121/ad5394`).
Every numbered result (Theorems 1–6 and Lemma 1) holds under its amended formulation using
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Below we record the compiled
typographical and algebraic discrepancies identified during formalization, each paired with a
concrete matrix witness in `Papers/arxiv_2211_16533/ErrataWitnesses.lean` (within namespace
`Papers.arxiv_2211_16533`).

1. **Sign discrepancy in Equation `(5)` (`main.tex:265`)**
   - **Compiled statement**: $ab = \frac{1}{2}\{a, b\} - \frac{1}{2}[a, b]$.
   - **Discrepancy and repair**: Because $\frac{1}{2}(ab + ba) - \frac{1}{2}(ab - ba) = ba$, the
     printed right-hand side equals $ba$ rather than $ab$ whenever $a$ and $b$ do not commute
     (whereas Equation `(6)` at `main.tex:273` prints the correct signs
     $a \cdot_+ b = \frac{1}{2}\{a, b\} + \frac{1}{2}[a, b] = ab$ and
     $a \cdot_- b = \frac{1}{2}\{a, b\} - \frac{1}{2}[a, b] = ba$).
   - **Formalized witness & repair**: `erratum_eq5_operator_product_counterexample` constructs
     self-adjoint $a, b \in M_2(\mathbb{C})$ with $ab \neq \frac{1}{2}\{a, b\} - \frac{1}{2}[a, b]$;
     `assocPosMul_eq_mul` and `assocNegMul_eq_mul_rev` prove both identities of Equation `(6)`.

2. **Missing imaginary unit in Equation `(7)` (`main.tex:282`)**
   - **Compiled statement**: $\Psi(t, a)(b) = e^{ita} b e^{-ta}$ for self-adjoint $a, b$ and
     $t \in \mathbb{R}$.
   - **Discrepancy and repair**: Omitting $i$ in the second exponent gives a non-unitary evolution
     that does not preserve self-adjointness and fails the infinitesimal generator identity
     $\left.\frac{d}{dt}\right|_{t=0} \Psi(t, a)(b) = i[a, b]$ in Equation `(8)` (`main.tex:292`).
     The standard unitary evolution is $\Psi(t, a)(b) = e^{ita} b e^{-ita}$.
   - **Formalized witness & repair**: `erratum_eq7_timeEvolution_counterexample` exhibits $t = 1$,
     $a = b = 1 \in M_2(\mathbb{C})$ violating self-adjointness and the $t = 0$ derivative;
     `timeEvolution` implements $e^{ita} b e^{-ita}$ and satisfies `hasDerivAt_timeEvolution_zero`,
     `timeEvolution_isSelfAdjoint`, and `timeEvolution_nonneg_iff`.

3. **Notational overload in the order-derivation decomposition (`main.tex:301`)**
   - **Compiled statement**: $\delta_a(x) := \frac{1}{2}(ax + xa^*) = \delta_a(x) + \delta_{ia}(x)$
     for $a \in \mathcal{J}(\mathcal{H})$.
   - **Discrepancy and repair**: Using $\delta_a$ on both sides treats $a$ simultaneously as a
     general operator and as its self-adjoint real part. Writing $a = h_1 + i h_2$ with
     self-adjoint $h_1, h_2$ yields $\delta_a(x) = \delta_{h_1}(x) + \delta_{i h_2}(x) =
     h_1 \circ x + h_2 \star x$.
   - **Formalization**: `exists_isSelfAdjoint_decomp`, `realOrderDeriv_decomp`, and
     `realOrderDeriv_eq_jordanMul_add_skewMul` in `JordanVariations.lean`.

4. **Jordan $\star$-homomorphism dichotomy in Section 2.2 prose (`main.tex:417`)**
   - **Compiled statement**: The prose summarizes Kadison's theorem (`Kadison1951`) as stating that
     every Jordan $\star$-homomorphism $\Phi : \mathcal{J}(\mathcal{H}_A) \to \mathcal{J}(\mathcal{H}_K)$
     satisfies either $\Phi(aa') = \Phi(a)\Phi(a')$ or $\Phi(aa') = \Phi(a')\Phi(a)$.
   - **Discrepancy and repair**: On reducible targets (non-factors), a Jordan $\star$-homomorphism
     splits via a central projection as a sum $\Phi = \Phi_1 + \Phi_2$ of a $\star$-homomorphism and
     a $\star$-anti-homomorphism, rather than globally satisfying one of the two alternatives.
   - **Formalized witness & repair**: `erratum_kadison_prose_counterexample` constructs the unital
     Jordan $\star$-homomorphism $X \mapsto \mathrm{diag}(X, X^T)$ from $M_2(\mathbb{C})$ into
     $M_4(\mathbb{C})$, which is neither a $\star$-homomorphism nor a $\star$-anti-homomorphism.
     Størmer's decomposition (`isDecomposable_iff_exists_cp_add_ccp`) is proved via central
     splitting (`exists_central_splitting_of_matrixUnits` and `exists_central_splitting_of_commute`).

5. **Basis dependence in the proof of Theorem 6 (`main.tex:464-478`)**
   - **Compiled statement**: In the proof of Theorem 6 (`thm: Choi revisited`), the Jamiołkowski
     expression $\rho^J_{\phi^*} = \sum_k e_k^* \otimes \phi^*(e_k)$ is evaluated for $\phi^* =
     \phi \circ *$ over an arbitrary Hilbert–Schmidt orthonormal basis $\{e_k\}$.
   - **Discrepancy and repair**: While $\phi \circ *$ is $\mathbb{C}$-linear as a map from the
     conjugate-opposite $C^*$-algebra $\mathcal{L}(\mathcal{H}_A)^{\mathrm{op}}$
     (`StarAlgCat.ConjOp ℂ M_n(ℂ)`), as a map on $M_n(\mathbb{C})$ itself it is conjugate-linear.
     Consequently, the Kronecker sum $\sum_k e_k^* \otimes \phi(e_k^*)$ depends on the choice of
     orthonormal basis $\{e_k\}$ and need not remain positive even when both $\phi$ and $\phi \circ *$
     are completely positive. Evaluating in the standard matrix-unit basis $\{|i\rangle\langle j|\}$
     (or any unitary conjugate $\{U |i\rangle\langle j| U^*\}$), or using the dual-space operator
     `jcMatrix`, preserves equivalence with complete positivity.
   - **Formalized witness & repair**: `erratum_thm6_basis_dependence_counterexample` shows that for
     $\phi = \mathrm{id}$ on $M_2(\mathbb{C})$, the sum $\sum_k e_k^* \otimes \phi(e_k^*)$ equals
     $-C(\mathrm{id})$ in the basis $\{i E_{ij}\}$ and $J(\mathrm{id})$ in the self-adjoint Pauli
     basis, failing positivity in both cases. Amended versions of Theorem 6 are proved in
     `choi_revisited_stdBasis`, `choi_revisited_unitaryBasis`, and `choi_revisited_jcMatrix`.

6. **Sesquilinearity and positivity mismatch in Equation `(14)` (`main.tex:504, 506, 509, 517`)**
   - **Compiled statements**:
     - Line 1 (`main.tex:504`): $(\rho^{CJ}_\phi, a^* \otimes b)_{\mathcal{L}(\mathcal{H}_A) \otimes \mathcal{L}(\mathcal{H}_B)} := (\phi_{\mathcal{L}(\mathcal{H}_A)^{\mathrm{op}} \to \mathcal{L}(\mathcal{H}_B)}(a), b)_{\mathcal{L}(\mathcal{H}_B)}$;
       line 2 (`main.tex:506`) writes $\phi^*_{\mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)}(a^*)$ with domain $\mathcal{L}(\mathcal{H}_A)$.
     - Line 3 (`main.tex:509`) and prose (`main.tex:517`): $(\rho^{CJ}_\phi, a \otimes b)_{\mathcal{L}(\mathcal{H}_A) \otimes \mathcal{L}(\mathcal{H}_B)} := (\phi^*(a), b)_{\mathcal{L}(\mathcal{H}_B)}$,
       followed by the claim that this $\rho^{CJ}_\phi$ is positive iff $\phi^*$ is completely positive.
   - **Discrepancy and repair**: For a $\mathbb{C}$-linear map $\phi : \mathcal{L}(\mathcal{H}_A)^{\mathrm{op}} \to \mathcal{L}(\mathcal{H}_B)$,
     viewing $a \mapsto \phi(\mathrm{conjOp}(a))$ as a function of $a \in \mathcal{L}(\mathcal{H}_A)$ is
     conjugate-linear in $a$, whereas the left-hand side of `main.tex:504` is $\mathbb{C}$-linear in
     $a$; hence no operator $\rho$ satisfies `main.tex:504` in general. For `main.tex:509`, interpreting
     $\phi^*(a)$ as $\phi(a^*)$ fixes sesquilinearity, and the unique solution is the Jamiołkowski
     operator $\rho = J(\phi)$, which fails positivity even when $\phi = \mathrm{id}$ on $M_2(\mathbb{C})$
     (for which both $\phi$ and $\phi \circ *$ are completely positive). Complete positivity of $\phi$
     corresponds instead to positivity of $C(\phi) = J(\phi \circ T)$ (`choi_theorem`) or `jcMatrix φ`.
   - **Formalized witnesses & repairs**: `erratum_eq14_sesquilinear_impossible` (for
     `starStarAlgEquiv` on $M_2(\mathbb{C})$) and `erratum_eq14_positivity_counterexample` (for
     $\phi = \mathrm{id}$ on $M_2(\mathbb{C})$); repaired pairings are proved in
     `hsInner_jamiolkowskiMatrix_kronecker_noStar`, `hsInnerConjOp_jamiolkowskiMatrix`, and
     `jamiolkowskiMatrix_nonneg_iff_isCompletelyPositive_comp_transpose`.

7. **Equations `(15)`–`(16)` and partial Hermitian adjoint `*\_A` (`main.tex:530, 533, 556, 559`)**
   - **Compiled statements**:
     - `main.tex:530` (repeated in Eq. `(16)` at `main.tex:556, 559`):
       $(\rho^{JC}_\phi, a^* \otimes b)_{\mathcal{L}(\mathcal{H}_A)^{\mathrm{op}} \otimes \mathcal{L}(\mathcal{H}_B)} := (\phi_{\mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)}(a), b)_{\mathcal{L}(\mathcal{H}_B)}$.
     - `main.tex:533`: $\rho^{JC}_\phi = (\rho^{CJ}_\phi)^{*_A}$, where $*_A$ denotes the Hermitian
       adjoint on $\mathcal{L}(\mathcal{H}_A)$.
   - **Discrepancy and repair**: Under the induced conjugate-opposite inner product
     (`hsInnerConjOpLeft`), pairing $\rho$ against $a^* \otimes b$ is conjugate-linear in $a$,
     whereas $(\phi(a), b)$ is $\mathbb{C}$-linear in $a$; pairing without the star (`hsInnerConjOpLeft ρ a b = hsInner (φ a) b`,
     proved in `hsInnerConjOpLeft_jcMatrix`) or using `(a*)ᵀ ⊗ b` under the standard inner product
     (`hsInnerDualLeft_jcMatrix`) holds identically. Likewise, no operator $F$ on
     $M_{2 \times 2}(\mathbb{C})$ acts as $a \otimes b \mapsto a^* \otimes b$ (by antilinearity of $*$),
     and entrywise partial adjoint `partialStarLeft` differs from `jcMatrix φ` even on unitary channels.
     The linear transformation mapping $J(\phi)$ to $JC(\phi)$ is the left partial transpose
     `partialTransposeLeft`.
   - **Formalized witnesses & repairs**: `erratum_eq15_eq16_jcMatrix_counterexample`,
     `erratum_eq15_partialStar_counterexample`, `hsInnerConjOpLeft_jcMatrix`, `hsInnerDualLeft_jcMatrix`,
     and `partialTransposeLeft_jamiolkowskiMatrix`.

## Source & Attribution

- **Title**: *Variations on the Choi-Jamiolkowski isomorphism*
- **Author(s)**: Markus Frembs, Eric G. Cavalcanti
- **Copyright**: Copyright © 2022 Markus Frembs, Eric G. Cavalcanti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16533 (`arXiv:2211.16533v1`); DOI: https://doi.org/10.1088/1751-8121/ad5394; arXiv quant-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, algebraic identities, numbered theorems (Theorems 1–6),
and Lemma 1 of Frembs and Cavalcanti (`arXiv:2211.16533v1`, `main.tex`)
on finite-dimensional complex matrix algebras `CStarMatrix n n ℂ` and conjugate-opposite
$C^*$-algebras `StarAlgCat.ConjOp ℂ A` (with general $C^*$-algebra statements proved for complete
positivity under `*` and the four-fold conjugate-opposite symmetries).

All results are proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and no additional axioms. Minor compiled-source statement and
proof discrepancies are repaired cleanly and paired with explicit finite-dimensional counterexamples
in `## Formalization Notes`.

## Module Map

- [`PaperLib/Analysis/CStarAlgebra/ConjOpposite.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CStarAlgebra/ConjOpposite.lean):
  Reusable $C^*$-algebra, `PartialOrder`, and `StarOrderedRing` instances on
  `StarAlgCat.ConjOp ℂ A`, together with the canonical `ℂ`-linear `⋆`-algebra isomorphism
  `StarAlgCat.ConjOp.starStarAlgEquiv : ConjOp ℂ A ≃⋆ₐ[ℂ] A`.
- [`Papers/arxiv_2211_16533.lean`](Papers/arxiv_2211_16533/):
  Public umbrella exporting all paper modules.
- [`Papers/arxiv_2211_16533/Defs.lean`](Papers/arxiv_2211_16533/Defs.lean):
  Hilbert–Schmidt inner product (`hsInner`, `hsInnerConjOp`), Jordan product `jordanMul`,
  commutator `lieBracket`, skew product `skewMul`, associative products `assocPosMul`/`assocNegMul`,
  order derivation `orderDeriv`, unitary time evolution `timeEvolution`, Jamiołkowski and Choi
  isomorphisms (`jamiolkowskiEquiv`, `choiFlatEquiv`), and map predicates
  (`IsHermiticityPreserving`, `IsPositiveMap`, `IsPositiveOnPureTensors`, `IsCompletelyPositive`,
  `IsDecomposable`, reusing canonical `QuantumInformation.IsTracePreserving`).
- [`Papers/arxiv_2211_16533/JamiolkowskiChoi.lean`](Papers/arxiv_2211_16533/JamiolkowskiChoi.lean):
  Hilbert–Schmidt orthonormal bases (`IsHSOrthonormalBasis`), basis independence of `J`
  (`jamiolkowski_basis_independent`), trace/inner-product duality
  (`hsInner_jamiolkowskiMatrix_kronecker`, `eq_jamiolkowskiMatrix_of_forall_hsInner`),
  de Pillis's theorem (`dePillis_theorem`), Jamiołkowski's theorems (`jamiolkowski_theorem_pos`,
  `jamiolkowski_theorem_trace`, `jamiolkowski_theorem_trace_iff`, using
  `QuantumInformation.IsTracePreserving`), Choi's theorem (`choi_theorem`), unitary
  basis-dependence of `C` (`exists_unitary_sum_kronecker_ne_choiFlatMatrix_fin_two`), and the
  dual-space variant `JC`
  (`jcEquiv`, `jc_basis_independent`, `isCompletelyPositive_iff_jcMatrix_nonneg`,
  `not_jamiolkowskiMatrix_id_nonneg`).
- [`Papers/arxiv_2211_16533/JordanVariations.lean`](Papers/arxiv_2211_16533/JordanVariations.lean):
  Section 2.1–2.3 formalization: Jordan/Lie algebra identities, transpose and conjugate-opposite
  `⋆`-equivalences (`transposeMulOpEquiv`, `conjOpStarAlgEquivMulOp`), order derivations and
  exponentiated time evolution (`realOrderDerivCLM`, `realOrderDeriv_decomp`,
  `timeEvolution_eq_exp_skewOrderDeriv`, `realOrderDeriv_exp_nonneg`), complexification of
  self-adjoint maps (`complexifySelfAdjoint`), Jordan versions of de Pillis and Jamiołkowski
  (`dePillis_jordan`, `dePillis_jordan_real`, `jamiolkowski_jordan_pos`,
  `jamiolkowski_jordan_trace`), Størmer central splitting and strict inclusion `CP ⊊ D`
  (`isDecomposable_iff_exists_cp_add_ccp`, `strict_inclusion_cp_ssubset_decomposable`), Lemma 1
  (`completePositivity_under_star`), Choi revisited (`choi_revisited_stdBasis`,
  `choi_revisited_unitaryBasis`, `choi_revisited_jcMatrix`), left partial transpose
  (`partialTransposeLeft_jamiolkowskiMatrix`), repaired pairings (`hsInnerDualLeft_jcMatrix`), and
  four-fold conjugate-opposite symmetry (`isCompletelyPositive_conjOpMap_iff`,
  `isCompletelyPositive_starStarAlgEquiv_comp_iff`,
  `isCompletelyPositive_comp_starStarAlgEquiv_iff_symm_comp`,
  `isCompletelyPositive_conjOpMap_comp_symm_iff`).
- [`Papers/arxiv_2211_16533/ErrataWitnesses.lean`](Papers/arxiv_2211_16533/ErrataWitnesses.lean):
  Concrete finite-dimensional counterexamples (`M_2(ℂ)` and `M_4(ℂ)`) witnessing the compiled
  source discrepancies documented in `## Formalization Notes`.

## Main Source Correspondence

| Paper Result (`main.tex`, `arXiv:2211.16533v1`) | Lean 4 Declaration (`Papers.arxiv_2211_16533.*`) |
|:--- |:--- |
| Eq. `(1)`–`(2)` (`J`, basis independence) | `jamiolkowskiEquiv`, `jamiolkowski_basis_independent`, `sum_kronecker_star_eq_jamiolkowskiMatrix` |
| Theorem 1 (de Pillis) | `dePillis_theorem` |
| Theorem 2 (Jamiołkowski positivity & trace) | `jamiolkowski_theorem_pos`, `jamiolkowski_theorem_trace`, `jamiolkowski_theorem_trace_iff` |
| Eq. `(3)`, Theorem 3 (Choi) | `choiFlatEquiv`, `choi_theorem`, `exists_unitary_sum_kronecker_ne_choiFlatMatrix_fin_two` |
| Eq. `(4)` (dual-space `JC`) | `jcEquiv`, `jc_basis_independent`, `sum_kronecker_unitary_dual_eq_jcMatrix`, `isCompletelyPositive_iff_jcMatrix_nonneg` |
| Eq. `(5)`–`(13)` (Jordan/Lie, time evolution, HS inner product) | `assocPosMul_eq_mul`, `assocNegMul_eq_mul_rev`, `timeEvolution`, `hasDerivAt_timeEvolution_zero`, `orderDeriv_eq_mul`, `hsInner_jamiolkowskiMatrix_kronecker`, `hsInnerConjOp_conjOp` |
| Theorem 4 (de Pillis for Jordan algebras) | `dePillis_jordan`, `dePillis_jordan_real` |
| Theorem 5 (Jamiołkowski for Jordan algebras) | `jamiolkowski_jordan_pos`, `jamiolkowski_jordan_pos_selfAdjoint`, `jamiolkowski_jordan_trace` |
| Decomposability & strict inclusion `CP ⊊ D` | `isDecomposable_iff_exists_cp_add_ccp`, `strict_inclusion_cp_ssubset_decomposable` |
| Lemma 1 (complete positivity under `*`) | `completePositivity_under_star`, `completePositivity_under_transposeMulOp` |
| Theorem 6 (Choi revisited) | `choi_revisited_stdBasis`, `choi_revisited_unitaryBasis`, `choi_revisited_jcMatrix` |
| Eq. `(14)`–`(16)` (variations & four-fold symmetry) | `hsInner_jamiolkowskiMatrix_kronecker_noStar`, `partialTransposeLeft_jamiolkowskiMatrix`, `hsInnerDualLeft_jcMatrix`, `isCompletelyPositive_conjOpMap_iff`, `isCompletelyPositive_conjOpMap_comp_symm_iff` |
