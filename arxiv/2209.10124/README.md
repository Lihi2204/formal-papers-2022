# Pseudo Core Invertibility in Banach \*-Algebras and Its Applications (`arXiv:2209.10124v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Huanyin Chen and Marjan Sheibani, *Pseudo core invertibility in Banach \*-algebras and its applications* (`arXiv:2209.10124v1`).

## Formalization Notes

The notes below record the five statement, proof-step, and typing discrepancies found in the compiled LaTeX source of Huanyin Chen and Marjan Sheibani, *Pseudo core invertibility in Banach \*-algebras and its applications* (`main.tex`, `arXiv:2209.10124v1`, dated `2022-09-21`, lines 1–703 prior to `\end{document}`). All counterexamples and amended theorems are verified in Lean 4 under standard Lean axioms inside `namespace Papers.arxiv_2209_10124` on genuine matrix, operator, and Hilbert-space carriers satisfying every standing assumption of the preprint.

---

### 1. Theorem 1.1(3): Omitted Exponent on the Right-Hand Side (`main.tex`, line 62)

- **Source statement (`arXiv:2209.10124v1`, Section 1, line 62)**:
  `There exists x ∈ A such that a^n x a^n = a and a^n R = x R = x^* R for some n ∈ ℕ.` (writing `R` for `A` and intending positive integers `n ≥ 1`).
- **Note**:
  The exponent `n` is omitted from the right-hand side (`a^n x a^n = a` instead of `a^n x a^n = a^n`). Whenever `a` is a nonzero nilpotent element of index `n ≥ 2`, `a` is pseudo-core invertible (with pseudo-core inverse `0`), yet `a^k = 0` for all `k ≥ n` prevents `a^k x a^k = a` when `k ≥ 2`; for `k = 0`, `a^0 x a^0 = a` forces `x = a`, which is not a unit so `a^0 A ≠ x A`; and for `k = 1`, even though `E₁₂` is von Neumann regular (`E₁₂ E₂₁ E₁₂ = E₁₂`), no `x` satisfies `a x a = a` simultaneously with `a A = x A = x^* A` (on `a = E₁₂`, those ideal equalities force `x 1 0 = 0`, whence `(E₁₂ x E₁₂) 0 1 = 0 ≠ 1`).
- **Counterexample ([`Papers/arxiv_2209_10124/Basic.lean`](Papers/arxiv_2209_10124/Basic.lean))**:
  `Papers.arxiv_2209_10124.exists_not_literal_thm1_cond3_finTwo` exhibits the nilpotent matrix unit `E₁₂ ∈ Matrix (Fin 2) (Fin 2) ℂ` (`E₁₂ ^ 2 = 0`), proves `IsPseudoCoreInvertible E₁₂`, and proves that no `x` and `n : ℕ` satisfy `E₁₂ ^ n * x * E₁₂ ^ n = E₁₂` together with `E₁₂ ^ n M = x M = x^* M`.
- **Adjusted formulation ([`Papers/arxiv_2209_10124/Basic.lean`](Papers/arxiv_2209_10124/Basic.lean))**:
  `Papers.arxiv_2209_10124.isPseudoCoreInvertible_tfae` replaces `a^n x a^n = a` by `a ^ n * x * a ^ n = a ^ n` with `1 ≤ n` and proves the full four-way equivalence in any unital `StarRing`.

---

### 2. Example 3.3: `a + b` Is Core Invertible (`main.tex`, lines 418–439)

- **Source statement (`arXiv:2209.10124v1`, Section 3, lines 418–439)**:
  In `A = ℂ^{2×2}` with conjugate transpose, choosing `a = [[i, 0], [0, 0]]` and `b = [[0, 0], [1, 0]]`, Example 3.3 verifies that `a` is `*-DMP`, `b^{\textcircled{D}} = 0`, `1 + a^{\textcircled{D}} b = 1 ∈ A^{\textcircled{D}}`, and `ab ≠ ba`, and asserts `a + b = [[i, 0], [1, 0]] ∉ A^{\textcircled{D}}`.
- **Note**:
  Every complex matrix is Drazin invertible, and in `ℂ^{2×2}` pseudo-core invertibility is equivalent to Drazin invertibility ([`HilbertDrazin.lean`](Papers/arxiv_2209_10124/HilbertDrazin.lean)); in fact `a + b = [[i, 0], [1, 0]]` has index `1` (`(a + b)^2 = i (a + b)`) and is core invertible with core inverse `x = (1 / 2) [[-i, 1], [-1, -i]]` satisfying `(a + b) x^2 = x`, `x (a + b)^2 = a + b`, and `((a + b) x)^* = (a + b) x`.
- **Counterexamples ([`Papers/arxiv_2209_10124/AdditiveWitnesses.lean`](Papers/arxiv_2209_10124/AdditiveWitnesses.lean))**:
  - `Papers.arxiv_2209_10124.exists_counterexample_literal_exam3_finTwo` verifies all stated properties of `a` and `b` in `Matrix (Fin 2) (Fin 2) ℂ` together with `IsCoreInvertible (a + b)` and `IsPseudoCoreInvertible (a + b)`.
  - `Papers.arxiv_2209_10124.exists_not_isPseudoCoreInvertible_add_of_not_commute_l2` provides an infinite-dimensional counterexample in `ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)` showing that the commutativity assumptions in Corollary 3.2 are indeed necessary: splitting the unilateral right shift `S` as `a = S P_even` and `b = S (1 - P_even)` gives `IsStarDMP a` (`a^2 = 0`), `IsPseudoCoreInvertible b` (`b^2 = 0`), `1 + pseudoCoreInverse a * b = 1` (pseudo-core invertible), `a * b ≠ b * a`, while `a + b = S` is not pseudo-core invertible.

---

### 3. Theorem 4.3 Proof Step: `Q^* P = P Q^*` Fails Without `C^* D = A C^*` (`main.tex`, lines 511–559)

- **Source proof (`arXiv:2209.10124v1`, Section 4, lines 524–558)**:
  Assuming `AB = BD`, `DC = CA`, and `B^* A = D B^*` (without `C^* D = A C^*`), lines 537–543 compute `Q^* P = P Q^*` by rewriting `C^* D` as `A C^*`.
- **Note**:
  Under the stated hypotheses of Theorem 4.3, `C^* D` need not equal `A C^*`, and consequently `Q^* P = P Q^*` need not hold. Nevertheless, on complex Hilbert spaces, the conclusion of Theorem 4.3 remains true (even without `B^* A = D B^*`) because pseudo-core invertibility coincides with Drazin invertibility and `1 + Q^D P` is invertible.
- **Counterexample ([`Papers/arxiv_2209_10124/BlockOperatorsWitnesses.lean`](Papers/arxiv_2209_10124/BlockOperatorsWitnesses.lean))**:
  `Papers.arxiv_2209_10124.exists_thm4_3_adj_comm_fail` constructs `X = Y = WithLp 2 (ℂ × ℂ)` with `A = C = D = [[1, 1], [0, 0]]` and `B = 0`, satisfying every hypothesis of Theorem 4.3 (including `B.adjoint ∘L A = D ∘L B.adjoint`) while `star Q * P ≠ P * star Q`.
- **Strengthened theorem ([`Papers/arxiv_2209_10124/BlockOperators.lean`](Papers/arxiv_2209_10124/BlockOperators.lean))**:
  `Papers.arxiv_2209_10124.isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_left` proves Theorem 4.3 on complex Hilbert spaces directly without requiring `B.adjoint ∘L A = D ∘L B.adjoint` (and `Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_isNilpotent_offDiag_left` proves the non-`C*` `StarRing` Peirce-block counterpart under the symmetric `Q^* P = P Q^*` hypotheses `star B * A = D * star B` and `star C * D = A * star C`).

---

### 4. Corollary 4.4: Swapped `(CB)`/`(BC)` Factors and `C^* A = D C^*` (`main.tex`, line 609)

- **Source statement (`arXiv:2209.10124v1`, Section 4, line 609)**:
  `If AB = BD, DC = CA, C^* A = D C^* and A (CB)^{\textcircled{D}} B D (BC)^{\textcircled{D}} C is nilpotent is nilpotent, then M has p-core inverse.`
- **Note**:
  1. For `A ∈ B(X)`, `B ∈ B(Y, X)`, `C ∈ B(X, Y)`, and `D ∈ B(Y)`, the expressions `(CB)^{\textcircled{D}} ∈ B(Y)` and `(BC)^{\textcircled{D}} ∈ B(X)` are swapped in `A (CB)^{\textcircled{D}} B D (BC)^{\textcircled{D}} C` (making the composition ill-typed when `X ≠ Y`), and `C^* A = D C^*` is likewise ill-typed when `X ≠ Y` (`C^* : Y → X`, `A : X → X`, `D : Y → Y`).
  2. Even when `X = Y` so that every product is well-typed, the literal statement of Corollary 4.4 is false: nilpotency of `A (CB)^{\textcircled{D}} B D (BC)^{\textcircled{D}} C` together with `C^* A = D C^*` does not imply that `M = [[A, B], [C, D]]` is pseudo-core invertible.
- **Counterexample ([`Papers/arxiv_2209_10124/BlockOperatorsWitnesses.lean`](Papers/arxiv_2209_10124/BlockOperatorsWitnesses.lean))**:
  `Papers.arxiv_2209_10124.exists_counterexample_literal_cor4_4` takes `X = WithLp 2 (ℓ² × ℓ²)`, `A = D = 1`, `B = [[0, 1], [0, 0]]`, and `C = [[0, 0], [T, 0]]` with diagonal operator `(T f)(n) = ((n + 1) / (n + 2)) f(n)`. Then `A`, `D`, `BC`, and `CB` are all core invertible, `AB = BD`, `DC = CA`, `C^* A = D C^*`, and `A (CB)^{\textcircled{D}} B D (BC)^{\textcircled{D}} C = 0`, yet `M = ContinuousLinearMap.blockOp A B C D` is injective and fails to be surjective (as `1 - T` is not surjective on `ℓ²`), so `M` is neither Drazin invertible nor pseudo-core invertible.
- **Adjusted formulations ([`Papers/arxiv_2209_10124/BlockOperators.lean`](Papers/arxiv_2209_10124/BlockOperators.lean))**:
  - `Papers.arxiv_2209_10124.isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_right` proves pseudo-core invertibility of `ContinuousLinearMap.blockOp A B C D` under `AB = BD`, `DC = CA`, and nilpotency of `A (BC)^{\textcircled{D}} B D (CB)^{\textcircled{D}} C` (dropping `C^* A = D C^*`).
  - `Papers.arxiv_2209_10124.isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_dual` proves the dual-inverse counterpart from Theorem 4.3 applied to `M^*`, assuming nilpotency of `A (BC)_{\textcircled{D}} B D (CB)_{\textcircled{D}} C` (with `dualPseudoCoreInverse`).
  - `Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_isNilpotent_offDiag_right` proves the non-`C*` `StarRing` Peirce-block counterpart under the symmetric `Q^* P = P Q^*` hypotheses (`star C * D = A * star C` and `star B * A = D * star B`) without invoking `M^*` duality.

---

### 5. Section 4 Domain/Involution Setup and Theorem 4.5 Unbound Index (`main.tex`, lines 448, 496, 612)

- **Section 4 operator typing, involution, and `C*` vs. non-`C*` scope (`main.tex`, lines 443–449, 496, 507, 655–656)**:
  Line 448 prints `B ∈ B(X, Y), C ∈ B(Y, X)` (swapped relative to `M = [[A, B], [C, D]] : X ⊕ Y → X ⊕ Y`, where `A ∈ B(X)`, `D ∈ B(Y)`, `BC ∈ B(X)`, and `CB ∈ B(Y)` require `B ∈ B(Y, X)` and `C ∈ B(X, Y)`). Furthermore, Section 4 states its results for general Banach spaces while invoking a `*`-involution on `B(X ⊕ Y)` (`A^* B = B D^*`, `D^* C = C A^*`, `M^*`); line 496 defines `T^* ∈ B(Y^*, X^*)` as the Banach dual conjugate, which changes codomains (`X^*` vs `X`) and does not equip `B(X ⊕ Y)` with an involution on non-Hilbert spaces. On complex Hilbert spaces, the formalization models Section 4 on orthogonal direct sums `WithLp 2 (X × Y)` using `ContinuousLinearMap.blockOp` and Hilbert-space adjoints. Without assuming `C*` structure (so that pseudo-core invertibility does not collapse to Drazin invertibility), [`BlockOperators.lean`](Papers/arxiv_2209_10124/BlockOperators.lean) also proves Theorem 4.1 (`Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_isNilpotent_pseudoCoreInverse_mul`), Corollary 4.2 (`Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_isNilpotent_mul_pseudoCoreInverse`), Theorem 4.3 (`Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_isNilpotent_offDiag_left` under the symmetric `Q^* P = P Q^*` hypotheses `star B * A = D * star B` and `star C * D = A * star C`), repaired Corollary 4.4 (`Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_isNilpotent_offDiag_right` under `star C * D = A * star C` and `star B * A = D * star B`, deduced without `M^*` duality), and Theorem 4.5 (`Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_mul_eq_zero_lower` and `Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_mul_eq_zero_lower_posDrazinIndex`) for Peirce decompositions `A + B + C + D` in arbitrary unital `StarRing`s with a star projection `p`. Conversely, `Papers.arxiv_2209_10124.exists_not_cor4_6_nonCStar_starAlgebra` in [`BlockOperatorsWitnesses.lean`](Papers/arxiv_2209_10124/BlockOperatorsWitnesses.lean) proves that Corollary 4.6 (`main.tex`, line 655) and its `M^* ∈ A^ⓒ ⇒ M ∈ A^ⓒ` duality step (`main.tex`, lines 507, 656) fail in non-`C*` finite-dimensional complex Banach `*-algebras` (exhibiting `M₃(ℂ)` with the `L²`-operator norm and the conjugate-linear Krein involution `X* = G Xᴴ G`, `G = diag(1, 1, -1)`).
- **Theorem 4.5 unbound `m` (`main.tex`, line 612)**:
  The hypothesis is written `\sum_{i=1}^{i(A)} A^{i-1} A^{\pi} B D^{m-i} = 0`, where `m` is unbound and the upper summation limit is written `i(A)` rather than `m` (the proof in line 623 invokes Lemma 2.5 on `Q = [[A, B], [0, D]]`, which requires `\sum_{i=1}^{m} A^{i-1} A^{\pi} B D^{m-i} = 0` for some `m ≥ i(A)`). In [`BlockOperators.lean`](Papers/arxiv_2209_10124/BlockOperators.lean), Theorem 4.5 is formalized both under the Lemma 2.5 existential hypothesis `∃ m ≥ posDrazinIndex A, ∑ i ∈ Finset.Icc 1 m, ... = 0` (`Papers.arxiv_2209_10124.isPseudoCoreInvertible_blockOp_of_mul_eq_zero_lower` and `Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_mul_eq_zero_lower`) and at the specialization `m = posDrazinIndex A` (`Papers.arxiv_2209_10124.isPseudoCoreInvertible_blockOp_of_mul_eq_zero_lower_posDrazinIndex` and `Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_mul_eq_zero_lower_posDrazinIndex`).

---

### Minor Proof-Text Notes

The following typographical or expositional notes in `main.tex` do not affect the truth of the compiled statements:

- **Lines 80–84**: double closing parentheses `))` in citations inside Lemmas 2.1–2.3.
- **Line 96 (Lemma 2.4 proof)**: factor `b` is dropped and exponents on `a^{m+1} a^D (a^m)^{(1,3)}` are misgrouped; the Lean proof in [`KeyLemmas.lean`](Papers/arxiv_2209_10124/KeyLemmas.lean) directly establishes `(1 - x * a) * b = 0 ↔ (1 - a * x) * b = 0`.
- **Line 100**: the upper-right Peirce block is printed `app^{\pi}` rather than `pap^{\pi}` (matching line 99).
- **Lines 150 and 192 (Lemma 2.5 proof)**: `k = max {m, i(b)}` is printed for `k = max {m, i(d)}` (and line 198 omits `a^{i-1}` in the sum expression).
- **Line 224 (Theorem 3.1 proof)**: missing closing parenthesis in `(1 - aa^{\textcircled{D}}`.
- **Lines 337–397 (Theorem 3.1 proof, Steps 2–3)**: bracket mismatches (`]`), symbol swaps (`p` for `q`, `b_1`/`b_4` for `d_1`/`d_4`, `(1 - b b^{\textcircled{D}})` for the idempotent factor, `(1 + a^{\textcircled{D}} b)^\#` for `^D`); the Lean proof establishes Theorem 3.1 via `Papers.arxiv_2209_10124.isPseudoCoreInvertible_add_of_isNilpotent`.
- **Lines 500–507 (Corollary 4.2 proof)**: while `(A^*)^{\textcircled{D}} ≠ (A^{\textcircled{D}})^*` in general (`Papers.arxiv_2209_10124.exists_pseudoCoreInverse_star_ne_star_pseudoCoreInverse`), nilpotency of `(A^*)^{\textcircled{D}} C^* (D^*)^{\textcircled{D}} B^*` does hold under Corollary 4.2's commutativity hypotheses; [`BlockOperators.lean`](Papers/arxiv_2209_10124/BlockOperators.lean) deduces Corollary 4.2 directly from Theorem 4.1 via Jacobson's nilpotency lemma (`IsNilpotent (U ∘L V) ↔ IsNilpotent (V ∘L U)`).
- **Line 609 (Corollary 4.4)**: `"is nilpotent"` is repeated twice.

## Source & Attribution

- **Title**: *Pseudo core invertibility in Banach \*-algebras and its applications*
- **Authors / Creators**: Huanyin Chen, Marjan Sheibani
- **Source**: https://arxiv.org/abs/2209.10124 (`arXiv:2209.10124v1` / `arXiv:2209.10124`, dated `2022-09-21`, `arXiv math.RA (2022)`; compiled TeX source `main.tex`)
- **Copyright**: Copyright © 2022 Huanyin Chen and Marjan Sheibani (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL https://creativecommons.org/licenses/by/4.0/, legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of warranties**: This adapted formalization is provided as-is without warranties of any kind under Section 5 of CC BY 4.0 (Disclaimer of Warranties and Limitation of Liability; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation notice**: The Lean 4 formalization modules (`Papers/arxiv_2209_10124/*.lean`) together with [`README.md`](README.md) are an AI-generated mathematical formalization adapted from the source preprint.
- **Non-endorsement notice**: No endorsement by or affiliation with the original authors, copyright holders, licensors, or arXiv is implied.

## Scope

All modules reside inside `namespace Papers.arxiv_2209_10124` and compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars (`megatheorem`s) and no open-conjecture or preprint hypotheses:

- **Sections 1–3 (arbitrary unital `StarRing`s)**: All algebraic results (Theorem 1.1, Lemmas 2.1–2.5, Theorem 3.1, and Corollary 3.2) are proved across general unital `StarRing`s rather than only complex Banach \*-algebras, strictly generalizing the source hypotheses. Where the paper writes `i(a)` (`drazinIndex a`) for summation bounds or powers at `posDrazinIndex a = max (drazinIndex a) 1`, both agree identically because units have `drazinSpectralIdempotent a = 0` (and Theorem 1.1(2) is proved in both `posDrazinIndex a` and `drazinIndex a` forms).
- **C\*-algebraic & Hilbert-space bridge ([`HilbertDrazin.lean`](Papers/arxiv_2209_10124/HilbertDrazin.lean))**: Using Kaplansky orthogonalization of idempotents (`PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy`), we prove that in every unital complex `CStarAlgebra` equipped with `[PartialOrder A] [StarOrderedRing A]` — and in particular in `H →L[ℂ] H` for any complex Hilbert space `H` — an element is Drazin invertible if and only if it is pseudo-core invertible, and group invertible if and only if it is core invertible (`IsPseudoCoreInvertible (star a) ↔ IsPseudoCoreInvertible a`).
- **Section 4 scope ([`BlockOperatorsDiag.lean`](Papers/arxiv_2209_10124/BlockOperatorsDiag.lean), [`BlockOperators.lean`](Papers/arxiv_2209_10124/BlockOperators.lean), [`BlockOperatorsWitnesses.lean`](Papers/arxiv_2209_10124/BlockOperatorsWitnesses.lean))**: On Hilbert spaces, Section 4 is formalized for bounded `2 × 2` block operators `ContinuousLinearMap.blockOp A B C D` (`PaperLib.Analysis.InnerProductSpace.BlockOperator`) acting on orthogonal direct sums `WithLp 2 (X × Y)` of complex Hilbert spaces `X` and `Y` rather than general Banach spaces, because defining a \*-algebra involution on `B(X ⊕ Y)` uses Hilbert-space adjoints (`ContinuousLinearMap.adjoint`) whereas the Banach dual conjugate `T* : Y* → X*` does not return to `X`. The domain/codomain swap `B : Y →L[ℂ] X`, `C : X →L[ℂ] Y` is corrected throughout. Within this Hilbert-space setting, Theorem 4.1, Corollary 4.2, Theorem 4.3 (strengthened by removing the unused `B.adjoint ∘L A = D ∘L B.adjoint` assumption), amended Corollary 4.4 (both `pseudoCoreInverse` and dual `dualPseudoCoreInverse` formulations), Theorem 4.5 (both existential `∃ m ≥ posDrazinIndex A` and `m = posDrazinIndex A` forms), Corollary 4.6, and explicit cross-space (`¬ Nonempty (X ≃L[ℂ] Y)`, `Module.finrank ℂ X ≠ Module.finrank ℂ Y`, `B ∘L C ≠ 0`, `C ∘L B = 1`) non-`*-DMP` witnesses are proved under standard Lean axioms. In addition, without assuming `C*` structure, Theorem 4.1, Corollary 4.2, Theorem 4.3 (`Q^* P = P Q^*` hypotheses), repaired Corollary 4.4 (`Q^* P = P Q^*` hypotheses, deduced without `M^*` duality), and Theorem 4.5 are proved in arbitrary unital `StarRing`s for Peirce block decompositions relative to a star projection `p` (`isPseudoCoreInvertible_peirce_*`, applicable to arbitrary unital Banach \*-algebras), while `exists_not_cor4_6_nonCStar_starAlgebra` proves that Corollary 4.6 and its `M*` duality step fail in non-`C*` finite-dimensional complex Banach \*-algebras.
- **Compiled TeX scope & formalization notes**: Covers all compiled mathematics in `main.tex` prior to `\end{document}` (`lines 1–703`). Statement, proof-step, and typing discrepancies in `arXiv:2209.10124v1` are documented with compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Overview

All declarations below are exported inside `namespace Papers.arxiv_2209_10124`:

| Module | Source Coverage | Main Declarations (`Papers.arxiv_2209_10124.*`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2209_10124/Defs.lean) | Shared carriers for §§2–3 | `StarProjectionCorner`, `compress`, `upperTriMatrix`, `IsStarDMP` |
| [`Basic.lean`](Papers/arxiv_2209_10124/Basic.lean) | Section 1 (`thm` 1.1) and `[GC, Thm 2.6]` square reduction | `isPseudoCoreInvertible_tfae`, `isPseudoCoreInvertible_iff_isDrazinInvertible_and_isOneThree_drazinIndex`, `exists_not_literal_thm1_cond3_finTwo`, `isPseudoCoreInvertible_of_sq`, `pseudoCoreInverse_of_sq` |
| [`KeyLemmas.lean`](Papers/arxiv_2209_10124/KeyLemmas.lean) | Section 2, Lemmas 2.1–2.4 | `commute_pseudoCoreInverse_of_commute`, `isPseudoCoreInvertible_mul_of_commute`, `pseudoCoreInverse_mul_of_commute`, `isPseudoCoreInvertible_add_of_mul_eq_zero`, `pseudoCoreInverse_add_of_mul_eq_zero`, `one_sub_pseudoCoreInverse_mul_eq_zero_iff`, `drazinSpectralIdempotent_mul_eq_zero_iff` |
| [`CornerCalculus.lean`](Papers/arxiv_2209_10124/CornerCalculus.lean) | Corner `p A p` & `StarRingEquiv` invariance for §§2–4 | `isDrazinInvertible_corner_iff`, `posDrazinIndex_corner`, `val_drazinInverse_corner`, `isPseudoCoreInvertible_corner_iff`, `val_pseudoCoreInverse_corner`, `isCoreInvertible_corner_iff`, `val_coreInverse_corner`, `isPseudoCoreInvertible_starRingEquiv_iff`, `map_pseudoCoreInverse_starRingEquiv`, `posDrazinIndex_starRingEquiv`, `isCoreInvertible_starRingEquiv_iff` |
| [`HilbertDrazin.lean`](Papers/arxiv_2209_10124/HilbertDrazin.lean) | C\*-algebraic & Hilbert-space Drazin ↔ pseudo-core equivalence for §4 | `isDrazinInvertible_star_iff`, `drazinInverse_star`, `drazinSpectralIdempotent_star`, `isOneThreeInvertible_of_isGroupInvertible_cstar`, `isGroupInvertible_iff_isCoreInvertible_cstar`, `isDrazinInvertible_iff_isPseudoCoreInvertible_cstar`, `isPseudoCoreInvertible_star_iff_cstar`, `isDrazinInvertible_iff_isPseudoCoreInvertible`, `isGroupInvertible_iff_isCoreInvertible`, `isPseudoCoreInvertible_adjoint_iff`, `drazinInverse_adjoint`, `posDrazinIndex_adjoint`, `drazinSpectralIdempotent_adjoint` |
| [`PeirceUpperTriangular.lean`](Papers/arxiv_2209_10124/PeirceUpperTriangular.lean) | Section 2, Lemma 2.5(2) and `[XS, Thm 2.5]` Peirce criterion | `peirce_split_of_lower_zero`, `isCoreInvertible_peirce_upper_iff`, `isPseudoCoreInvertible_peirce_upper_iff` |
| [`MatrixUpperTriangular.lean`](Papers/arxiv_2209_10124/MatrixUpperTriangular.lean) | Section 2, Lemma 2.5(1) and `[XS, Thm 2.5]` matrix criterion | `isCoreInvertible_matrix_upper_iff`, `isPseudoCoreInvertible_matrix_upper_iff` |
| [`AdditiveNilpotent.lean`](Papers/arxiv_2209_10124/AdditiveNilpotent.lean) | Section 3 nilpotent perturbation & unit invariance | `isPseudoCoreInvertible_mul_iff_of_commute`, `isPseudoCoreInvertible_add_of_isNilpotent` |
| [`AdditiveCommuting.lean`](Papers/arxiv_2209_10124/AdditiveCommuting.lean) | Section 3, Theorem 3.1, `[GCK, Thm 2.10]`, Corollary 3.2 | `isPseudoCoreInvertible_add_iff_of_commute`, `IsStarDMP.isPseudoCoreInvertible_and_eq`, `IsStarDMP.isPseudoCoreInvertible`, `IsStarDMP.pseudoCoreInverse_eq_drazinInverse`, `IsStarDMP.mul_pseudoCoreInverse_eq`, `isPseudoCoreInvertible_add_iff_of_isStarDMP` |
| [`AdditiveWitnesses.lean`](Papers/arxiv_2209_10124/AdditiveWitnesses.lean) | Section 3, Example 3.3 refutation & `ℓ²` witnesses | `exists_counterexample_literal_exam3_finTwo`, `exists_not_isPseudoCoreInvertible_add_of_not_commute_l2`, `exists_thm3_1_nonStarDMP_l2_witness` |
| [`BlockOperatorsDiag.lean`](Papers/arxiv_2209_10124/BlockOperatorsDiag.lean) | Section 4 diagonal/off-diagonal `blockOp` pseudo-core API | `isPseudoCoreInverseOf_blockDiag`, `isPseudoCoreInvertible_blockDiag_iff`, `pseudoCoreInverse_blockDiag`, `isPseudoCoreInvertible_blockOffDiag_of_sq`, `pseudoCoreInverse_blockOffDiag` |
| [`BlockOperators.lean`](Papers/arxiv_2209_10124/BlockOperators.lean) | Section 4 (`thm` 4.1, `cor` 4.2, `thm` 4.3, `cor` 4.4, `thm` 4.5, `cor` 4.6) and non-`C*` Peirce-block generalizations | `isPseudoCoreInvertible_blockOp_of_isNilpotent_pseudoCoreInverse_mul`, `isPseudoCoreInvertible_blockOp_of_isNilpotent_mul_pseudoCoreInverse`, `isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_left`, `isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_right`, `isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_dual`, `isPseudoCoreInvertible_blockOp_of_mul_eq_zero_lower`, `isPseudoCoreInvertible_blockOp_of_mul_eq_zero_lower_posDrazinIndex`, `isPseudoCoreInvertible_blockOp_of_mul_eq_zero_upper`, `isPseudoCoreInvertible_peirce_of_isNilpotent_pseudoCoreInverse_mul`, `isPseudoCoreInvertible_peirce_of_isNilpotent_mul_pseudoCoreInverse`, `isPseudoCoreInvertible_peirce_of_isNilpotent_offDiag_left`, `isPseudoCoreInvertible_peirce_of_isNilpotent_offDiag_right`, `isPseudoCoreInvertible_peirce_of_mul_eq_zero_lower`, `isPseudoCoreInvertible_peirce_of_mul_eq_zero_lower_posDrazinIndex` |
| [`BlockOperatorsWitnesses.lean`](Papers/arxiv_2209_10124/BlockOperatorsWitnesses.lean) | Section 4 proof/statement counterexamples & non-`*-DMP` cross-space witness | `exists_pseudoCoreInverse_star_ne_star_pseudoCoreInverse`, `exists_thm4_3_adj_comm_fail`, `exists_counterexample_literal_cor4_4`, `exists_section4_nonStarDMP_witness`, `exists_not_cor4_6_nonCStar_starAlgebra` |

## Building & Verification

```bash
lake build
MODS=$(for f in Papers/arxiv_2209_10124/*.lean; do echo "Papers.arxiv_2209_10124.$(basename "$f" .lean)"; done)
lake exe runLinter --no-build $MODS
lake exe module-system 'Papers.arxiv_2209_10124'
lake exe axioms $(for m in $MODS; do echo "--module $m"; done)
```
