# The Supergeometric Algebra (`arXiv:2212.11998`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrew J. S. Hamilton, *The Supergeometric Algebra* (`arXiv:2212.11998`, published in *Advances in Applied Clifford Algebras* (2023) 33:12, DOI `10.1007/s00006-022-01256-6`). Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero open-conjecture hypotheses.

## Formalization Notes

Five mathematical statements in the compiled TeX source (`spinor_22.tex`, `arXiv:2212.11998`) admit boundary or sign counterexamples under the paper's standing assumptions. Each item below cites the compiled location, states a formal counterexample on canonical carriers, and identifies the sharp amended theorem verified under standard Lean axioms in [Errata.lean](Papers/arxiv_2212_11998/Errata.lean) (building on [OddDimensions.lean](Papers/arxiv_2212_11998/OddDimensions.lean), [BrauerWeyl.lean](Papers/arxiv_2212_11998/BrauerWeyl.lean), [ParityTime.lean](Papers/arxiv_2212_11998/ParityTime.lean), [ParityChiral.lean](Papers/arxiv_2212_11998/ParityChiral.lean), [Conjugation.lean](Papers/arxiv_2212_11998/Conjugation.lean), and [Examples.lean](Papers/arxiv_2212_11998/Examples.lean)).

### 1. Sign of `\varepsilon \bepsilon_a` in odd dimensions (Section 2.4, Equation (23), lines 1156–1167)

- **Source statement**: Equation (23) (Section 2.4) states in arbitrary dimension `N` that `\varepsilon \bepsilon_a = (\prod_{a_k = \uparrow} (-1)^{k-1}) \bepsilon_{\bar a}`.
- **Note**: While true for even `N = 2n` (`evenSpinorMetric_mulVec_basisSpinor`), in odd dimension `N = 2n + 1` the standard spinor metric is `\varepsilon_{2n+1} = \varepsilon_{2n} \varkappa_{2n}`, and `\varkappa_{2n} \bepsilon_a = (-1)^{|\downarrow(a)|} \bepsilon_a`. Thus each down bit contributes an additional factor of `-1`, so the stated formula holds if and only if the number of down bits in `a` is even, and has the opposite sign whenever the number of down bits is odd.
- **Counterexample (`N = 3`, `a = \downarrow`)**: In `erratum_sign_spinorMetric_odd_three_counterexample`, taking `n = 1` (`N = 3`) and `a = fun _ ↦ false` gives `\varepsilon_3 \bepsilon_\downarrow = -\bepsilon_\uparrow`, whereas the unadjusted product `\prod_{a_k = \uparrow} (-1)^{k-1}` is `1` and predicts `+\bepsilon_\uparrow`. (By contrast, the alternative spinor metric formula, Equation (24), holds verbatim in both even and odd dimensions.)
- **Formalization**: `oddSpinorMetric_mulVec_basisSpinor` in [OddDimensions.lean](Papers/arxiv_2212_11998/OddDimensions.lean) and `oddSpinorMetric_mulVec_basisSpinor_eq_factor` / `oddSpinorMetric_mulVec_basisSpinor_eq_stated_iff` in [Errata.lean](Papers/arxiv_2212_11998/Errata.lean).

### 2. Unimodular even multivectors vs. `Spin(N)` at `N = 0` (Section 2.3, lines 956–958)

- **Source statement**: The text states that "only in dimensions `N \le 5` are all even, unimodular multivectors also rotors."
- **Note**: At `N = 0` (`0 \le 5`), the Clifford algebra `Cl(0, 0) \cong \mathbb{R}` has trivial rotor group `Spin(0) = \{1\}`, whereas `-1 \in Cl(0, 0)` is even and unimodular (`(-1)\widetilde{(-1)} = 1`).
- **Counterexample (`N = 0`)**: `neg_one_even_mul_reverse_notMem_spinGroup_toUnits_range_zero` in [BrauerWeyl.lean](Papers/arxiv_2212_11998/BrauerWeyl.lean) and `erratum_even_unimodular_not_spin_at_zero_and_sharp` in [Errata.lean](Papers/arxiv_2212_11998/Errata.lean) verify that `-1` is an even unimodular unit of `Cl(0, 0)` outside `Spin(0)` (and `range_spinGroup_toUnits_ne_evenUnitaryGroup_zero` shows strict inclusion).
- **Formalization**: All even unimodular elements are rotors precisely for `1 \le N \le 5` (`mem_spinGroup_of_even_mul_reverse`, `mem_spinGroup_toUnits_range_of_even_mul_reverse`), failing at `N = 0` and for all `N \ge 6` (`exists_even_mul_reverse_notMem_spinGroup_toUnits_range`).

### 3. Chiral projection operators satisfy `P^2 = P`, not `P^2 = 1` (Section 5, lines 2570–2573)

- **Source statement**: Section 5 states that `P_R` and `P_L` defined by `\tfrac{1}{2}(1 \pm \varkappa_N)` "are projection operators because their squares are one, `(P_R)^2 = (P_L)^2 = 1`, and their product is zero, `P_R P_L = 0`."
- **Note**: Projection operators are idempotent (`P^2 = P`), not involutions (`P^2 = 1`). Because `\varkappa_{2n}^2 = 1` and `\mathrm{Tr}(\varkappa_{2n}) = 0` for `n \ge 1`, `P_R^2 = P_R \ne 1` for all `n \ge 1`, and `P_L^2 = P_L \ne 1` for all `n \ge 0` (at `n = 0`, `P_L = 0 \ne 1`).
- **Counterexample**: `erratum_chiralProj_sq_eq_self_ne_one` in [Errata.lean](Papers/arxiv_2212_11998/Errata.lean) (from `chiralProjR_ne_one` and `chiralProjL_ne_one` in [ParityChiral.lean](Papers/arxiv_2212_11998/ParityChiral.lean)) proves `P_R^2 \ne 1` for every `n \ge 1` and `P_L^2 \ne 1` for every `n \ge 0`, both as `2^n \times 2^n` matrices and inside `Cl(2n, \mathbb{C})`.
- **Formalization**: `chiralProjR_mul_self` (`P_R^2 = P_R`), `chiralProjL_mul_self` (`P_L^2 = P_L`), `chiralProjR_mul_chiralProjL` (`P_R P_L = 0`), and `chiralProjR_add_chiralProjL` (`P_R + P_L = 1`) in [ParityChiral.lean](Papers/arxiv_2212_11998/ParityChiral.lean).

### 4. Indefiniteness of `\bar{\psi} \cdot \psi` requires an additional condition when `N` is odd (Section 6.1, lines 2860–2863)

- **Source statement**: Lines 2860–2863 state without qualification that "with one or more time dimensions the scalar product of a spinor with its conjugate can be either positive or negative (or zero)."
- **Note**: Earlier in Section 6.1 (lines 2772–2774, defining the conjugation operator `\Cp` in arbitrary dimension), the paper itself notes that when `N = K + M` is odd in the projected convention of Section 4.1, `\mathrm{Tr}(\bGamma) = 0` requires at least one spatial dimension (`1 \le K`). When `K = 0` and `M = 1` (`N = 1`, `1 \le M`), the spinor space has dimension `2^{[1/2]} = 1` and `\bGamma = \pm 1`, so `\bar{\psi} \cdot \psi = \psi^\dagger \bGamma \psi` has constant sign and cannot take both positive and negative values.
- **Counterexample (`K = 0`, `M = 1`)**: `erratum_conjSpinor_scalar_nonneg_zero_one` proves `timelikeGamma 0 1 = 1`, `conjOpStd 0 1 = 1`, and `\mathrm{Re}(\bar{\psi} \cdot \psi) \ge 0` for every spinor `\psi` (no spinor gives a negative scalar product); `erratum_any_hermitian_involution_zero_one_not_indef` shows that for any `1 \times 1` Hermitian involution `\bGamma` (independent of sign convention), `\psi^\dagger \bGamma \psi` cannot assume both positive and negative values.
- **Formalization**: `spinorScalar_conjSpinor_indef_of_timelike` in [Conjugation.lean](Papers/arxiv_2212_11998/Conjugation.lean) constructs both positive and negative witnesses under the sharp hypothesis `1 \le M` and `((K + M) % 2 = 0 \lor 1 \le K)`.

### 5. Sign discrepancy in `\varepsilon_{\mathrm{alt}} \equiv \varkappa_N \varepsilon` for `N \equiv 3 \pmod 4` (Section 2.4, Equation (20), lines 1064–1072, and Appendix A, lines 3357–3372)

- **Source statement**: Equation (20) (Section 2.4) states in arbitrary dimension `N` that `\varepsilon_{\mathrm{alt}} \equiv \varkappa_N \varepsilon = \prod_{k=1}^{[N/2]} i\bgamma_k^-`, and Appendix A (lines 3357–3372) states in `N = 3` that `\varepsilon` from Equation (19) or Equation (20) equals `i\bgamma_1^- = [[0, 1], [-1, 0]]`.
- **Note**: In even dimensions `N = 2n`, `\varkappa_{2n} \varepsilon_{2n} = \prod_{k=1}^n i\bgamma_k^-` holds verbatim (`evenAltSpinorMetric_eq_evenChiralOpMat_mul`). However, in odd dimension `N = 2n + 1` under the projected convention `\varkappa_{2n+1} = 1` (Section 4.1) and `\varepsilon_{2n+1} = \varepsilon_{2n} \varkappa_{2n}` (Equation (19)), `\varepsilon_{2n+1}` equals `(-1)^n \prod_{k=1}^n i\bgamma_k^-` (`oddSpinorMetric_eq_sign_evenAltSpinorMetric`). Consequently, `\varkappa_{2n+1} \varepsilon_{2n+1} = (-1)^n \prod_{k=1}^n i\bgamma_k^-`, matching Equation (20) if and only if `n` is even (`N \equiv 1 \pmod 4`) and differing by `-1` whenever `n` is odd (`N \equiv 3 \pmod 4`). In particular, at `N = 3` (`n = 1`), `\varepsilon_3 = -i\bgamma_1^- = -\varepsilon_{\mathrm{alt}, 2} = -\mathtt{TauCeti.diracEpsilon}`, opposite in sign to the Appendix A formula (lines 3357–3372).
- **Counterexample (`N = 3`, `n = 1`)**: `erratum_altSpinorMetric_odd_three_counterexample` in [Errata.lean](Papers/arxiv_2212_11998/Errata.lean) proves `oddChiralOpMat 1 * oddSpinorMetric 1 = -evenAltSpinorMetric 1`, `oddChiralOpMat 1 * oddSpinorMetric 1 ≠ evenAltSpinorMetric 1`, `oddSpinorMetric 1 = -TauCeti.diracEpsilon`, and `oddSpinorMetric 1 ≠ TauCeti.diracEpsilon`.
- **Formalization**: `oddChiralOpMat_mul_oddSpinorMetric` (`oddChiralOpMat n * oddSpinorMetric n = (-1 : \mathbb{C})^n \cdot \mathrm{evenAltSpinorMetric}\,n`) and `oddChiralOpMat_mul_oddSpinorMetric_eq_stated_iff` (`↔ Even n`) in [Errata.lean](Papers/arxiv_2212_11998/Errata.lean).

## Source & Attribution

- **Title**: *The Supergeometric Algebra*
- **Author(s)**: Andrew J. S. Hamilton
- **Copyright**: Copyright © 2022 Andrew J. S. Hamilton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11998 (`arXiv:2212.11998v1`); DOI: https://doi.org/10.1007/s00006-022-01256-6; Adv. Appl. Clifford Algebras (2023) 33:12
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers all mathematical constructions, theorems, tables, diagrams, and appendices of the compiled TeX source (`spinor_22.tex`):

- **Section 1 & Section 6.1 (Discrete symmetries and `Spin(11, 1)` vs. `Spin(3, 1)`)**: Cartan–Bott period-8 periodicity across all signatures `(K, M)`, equality of discrete symmetries for `Spin(11, 1)` and `Spin(3, 1)`, and general-signature spinor conjugation.
- **Section 2 (Multivectors, spinors, rotors, spinor metric)**: orthonormal/chiral basis vectors, right-handed plane rotations (`Figure 1`, `spinorchart.pdf`), Lorentz boosts, conserved `k`-charges, bitcode basis spinors, standard and alternative spinor metrics (Tables 1–2), spinor scalar products, column/row spinors, exclusion principle, outer products, associative rule, and the comparison between even unimodular multivectors and `Spin(N)` (`1 ≤ N ≤ 5` vs. `N = 0` and `N ≥ 6`).
- **Section 3 (Algebra of outer products in even dimensions)**: inductive chiral representation for both standard and alternative spinor metrics, the Brauer–Weyl `AlgEquiv` isomorphism in `2n` dimensions, minimality of `2^n × 2^n` matrices, coefficient inversion formulas, trace identities, and unitarity/Hermiticity/trace/determinant properties of `p`-vectors.
- **Section 4 (Odd dimensions, parity/time reversal, and embeddings)**: version-1 projection modulo `\varkappa_N = 1` (isomorphism onto `2^n × 2^n` matrices and extra `N - 1` rotations), parity and time reversal classification (Table 4) and odd-`N` obstruction, and version-2 embeddings of `Spin(K, M)` into `Spin(K + 1, M)` and `Spin(K, M + 1)` (pure `P` for odd `K` and pure `T` for even `K`) with primed spinor metrics (Appendix C).
- **Section 5 (Chiral subalgebras)**: chiral projection operators `P_R` and `P_L`, Hodge-dual expression, outer-product chirality, rotational invariance in even dimensions and odd-`N` version 2, and non-invariance in odd-`N` version 1.
- **Section 6 (Conjugation and real subalgebras)**: timelike involution `\bGamma`, conjugation operator `\Cp = \varepsilon \bGamma^\top`, closure of `Spin(K, M)` under complex conjugation, rotor equivariance, Table 3, conjugate spinor scalar products, multivector conjugation, outer-product conjugation, and full coefficient/basis characterizations of the real subalgebra `\bar{a} = a` (including `Cl(3, 1)`).
- **Appendices A & B (Pauli and Dirac examples)**: all Pauli (`N = 2, 3`) and Dirac (`N = 3 + 1`) identities (including all 16 Dirac outer products and Newman–Penrose correspondence), bridged directly to `TauCeti.pauli`, `TauCeti.pauliCoord`, `TauCeti.diracEpsilon`, `TauCeti.diracGamma`, `TauCeti.diracChirality`, and `TauCeti.diracClifford`.

Informal physical remarks in Section 1 and Section 7 (such as analogies with quantum field theory creation/annihilation operators, supersymmetry, and string/M-theory branes, as well as the philosophical conclusions in Section 7) are non-mathematical prose and lie outside the formal Lean theorems. Five mathematical statement discrepancies identified in the source text are documented with counterexamples and amended theorems in `Papers/arxiv_2212_11998/Errata.lean` and `## Formalization Notes`.

## Module Map

- [BlockMatrix.lean](Papers/arxiv_2212_11998/BlockMatrix.lean) — Euclidean quadratic forms, bitcodes, inductive block matrices, and chiral basis spinors.
- [ChiralRep.lean](Papers/arxiv_2212_11998/ChiralRep.lean) — Even-dimensional chiral gamma matrices, pseudoscalar, chiral operator, spinor metrics, and Tables 1–2.
- [Superalgebra.lean](Papers/arxiv_2212_11998/Superalgebra.lean) — Row spinors, scalar/outer products, `(1 + 2^n) × (1 + 2^n)` supergeometric block algebra, exclusion principle, associative rule, and coefficient inversion.
- [BrauerWeyl.lean](Papers/arxiv_2212_11998/BrauerWeyl.lean) — Even-dimensional Brauer–Weyl isomorphism, minimality, `p`-vector properties, `Spin(2n)` action, plane rotations (Figure 1), and unimodular even multivectors vs. `Spin(N)`.
- [OddDimensions.lean](Papers/arxiv_2212_11998/OddDimensions.lean) — Odd-dimensional projection (`\varkappa_N = 1`), all-`N` Tables 1–2, Cartan–Bott periodicity, and extra odd rotations.
- [ParityTime.lean](Papers/arxiv_2212_11998/ParityTime.lean) — Parity and time reversal (Table 4) and odd-`N` embeddings into `Spin(K + 1, M)` and `Spin(K, M + 1)` across arbitrary signatures `(K, M)`.
- [ParityChiral.lean](Papers/arxiv_2212_11998/ParityChiral.lean) — Primed spinor metrics (Appendix C) and Section 5 chiral projections and invariance laws.
- [Signature.lean](Papers/arxiv_2212_11998/Signature.lean) — General signature `(K, M)` Clifford representations, Lorentz boosts, and complex-conjugation closure of `Spin(K, M)`.
- [Conjugation.lean](Papers/arxiv_2212_11998/Conjugation.lean) — Timelike involution `\bGamma`, conjugation operator `\Cp`, Table 3, `Spin(11, 1)` vs. `Spin(3, 1)` discrete symmetries, and conjugate spinor scalar products.
- [RealSubalgebra.lean](Papers/arxiv_2212_11998/RealSubalgebra.lean) — Conjugate multivectors, spinor outer-product conjugation, orthonormal basis spanning, and real subalgebras.
- [Examples.lean](Papers/arxiv_2212_11998/Examples.lean) — Pauli (`N = 2, 3`) and Dirac (`N = 3 + 1`) examples (Appendices A–B) and bridges to `TauCeti.pauli` and `TauCeti.dirac*`.
- [Errata.lean](Papers/arxiv_2212_11998/Errata.lean) — Genuine-carrier counterexamples and sharp amended theorems for the five source discrepancies.
- [Papers/arxiv_2212_11998.lean](Papers/arxiv_2212_11998/) — Umbrella module exporting the full formalization.

All modules build cleanly and verify under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
