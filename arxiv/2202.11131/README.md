# Formalization of *Rational twisted series* (`arXiv:2202.11131`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Masood Aryapoor, *"Rational twisted series"*, `arXiv:2202.11131` (2022), constructed in `namespace Papers.arxiv_2202_11131` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All sections of the source paper (`RationalTwistedSeries_arxiv.tex`) are formalized with zero `sorry`s, with two minor statement discrepancies formally witnessed by counterexamples under standard Lean axioms and repaired in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Rational twisted series*
- **Author(s)**: Masood Aryapoor
- **Copyright**: Copyright © 2022 Masood Aryapoor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.11131 (`arXiv:2202.11131v1`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Generality**: Sections 2–5 hold for an arbitrary commutative field `K` and an arbitrary ring endomorphism `σ : K →+* K` (not assumed surjective, witnessed over `FractionRing (Polynomial ℚ)` with `X ↦ X²`). Section 6 assumes `σ : K ≃+* K` is a field automorphism, matching the source text, with noncommutative finite-field witnesses over `GaloisField 2 2` equipped with the Frobenius automorphism.
- **Discrepancies**: Two minor statement discrepancies in Section 6.4 (`1 ∉ H(σ)` under unital subrings and the missing rationality assumption in Lemma 6.4 item (iii)) are refuted under standard Lean axioms and repaired; see [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2202_11131.lean](Papers/arxiv_2202_11131/) — Root umbrella re-exporting all seven modules of the formalization.
- [Basic.lean](Papers/arxiv_2202_11131/Basic.lean) — Canonical carriers `SkewPoly` (`TauCeti.OreExtension`), `SkewFrac` (`GoldieQuotient`), and `SkewSeries` (`Ring.SkewFormalPowerSeries`); `IsDomain` and `IsLeftOreDomain` for `K[[T; σ]]`; geometric inverse formula `(1 - g)⁻¹ = ∑ g^i`; embeddings `polyToSeries` and `fracToSeriesFrac`; rationality `IsRational` with subring/inversion closure; right `Kᵐᵒᵖ`-vector space structure and shift operator `shift` (Lemma 3.1).
- [Rationality.lean](Papers/arxiv_2202_11131/Rationality.lean) — Eventual linear recurrence rationality criterion `isRational_iff_linearRecurrence` (Theorem 2.1), unit-constant-term left fractions `exists_left_fraction_coeff_zero_eq_one` (Corollary 2.2), twisted Hankel matrices `hankelTwistedMatrix`, and Kronecker's lemma `isRational_iff_eventually_det_hankelTwistedMatrix_eq_zero` (Lemma 2.3, Section 2.5).
- [Recognizable.lean](Papers/arxiv_2202_11131/Recognizable.lean) — `σ`-linear representations `SigmaLinearRep`, `IsRep`, `IsRecognizable`, generating series `X (I_m - AT)⁻¹ Y`, shift stability characterizations `isRecognizable_iff_mem_finiteDimensional_stable` (Proposition 3.2), `isRecognizable_iff_shift_pow_mem_span`, `shift_pow_mem_span_iff_smallestStableSubspace_eq_span`, and `isRecognizable_iff_smallestStableSubspace_eq_span` (Proposition 3.4), `isRecognizable_iff_forward_recurrence` (Corollary 3.5), shift product/inverse formulas (`shift_mul`, `shift_inv_of_unit`, Lemma 3.6), noncommutative block-matrix Schur inversion (`isRational_entries_inv_one_sub`, Lemma 3.7), closure under multiplication and inversion (`IsRecognizable.mul`, `IsRecognizable.inv_of_unit`, Lemma 3.8), and equivalence `isRational_iff_isRecognizable` (Theorem 3.9).
- [HadamardAndIdeals.lean](Papers/arxiv_2202_11131/HadamardAndIdeals.lean) — Hadamard product `hadamard` (Section 3.3, Lemma 3.10) and rationality closure `IsRational.hadamard` (Theorem 3.11); dual functional `evalDual`, linear isomorphism `seriesEquivDual`, left `K[T; σ]`-action `circ` (Lemma 4.1, Equation (4.1)), syntactic left ideal `syntacticIdeal` and maximality inside `ker (evalDual f)` (Lemma 4.2), `seriesRank` and `seriesNatRank`, quotient equivalence `quotSyntacticIdealEquivSmallestStable`, Theorem 4.3, and `isRational_iff_syntacticIdeal_ne_bot` (Corollary 4.4).
- [ReducedReps.lean](Papers/arxiv_2202_11131/ReducedReps.lean) — Reduced `σ`-linear representations `IsReduced` (Section 5), existence `exists_isReduced_of_isRational`, dimension/rank equality `rank_eq_dim_of_isReduced` (Lemma 5.1), ideal kernel and spanning properties (`syntacticIdeal_eq_ker_repEval`, `span_sigmaProd_mul_eq_top_of_isReduced`, Proposition 5.2), `σ`-similarity `SigmaSimilar` and uniqueness up to `σ`-similarity `reduced_reps_sigmaSimilar` (Theorem 5.3), plus non-surjective endomorphism witnesses over `ℚ(X)`.
- [MinimalFractions.lean](Papers/arxiv_2202_11131/MinimalFractions.lean) — Automorphism bridges (`SkewPolynomialRing`, `SkewLaurentSeries`, right Euclidean division `exists_right_div_mod`), coprimality and comaximality (`LeftCoprime`, `RightCoprime`, `leftCoprime_iff_right_comaximal`), existence, uniqueness, and divisibility of minimal left/right fractions (Lemma 6.1), left and right twisted reciprocal polynomials `leftReciprocal` (`Q_*`) and `rightReciprocal` (`Q^*`), minimal twisted polynomial `minPoly`, `minPoly_eq_X_pow_mul_leftReciprocal_and_rightReciprocal_eq` (Proposition 6.2), and exact rank formula `rank_eq_max_degree` (Corollary 6.3).
- [RegularAlgebra.lean](Papers/arxiv_2202_11131/RegularAlgebra.lean) — Fraction degree `fracDegree` and `seriesToFrac`, regular twisted series `IsRegularSeries` and `regularNonUnitalSubring`, formalized counterexamples to two minor Section 6.4 statement discrepancies (`one_notMem_regularSeries`, `not_exists_subring_regularSeries`, `factorialSeries`, `not_characRegular_unguarded_item_iii`), four-way equivalence `regular_tfae` (Lemma 6.4), Kronecker product representation `kroneckerRep`, Hadamard closure `IsRegularSeries.hadamard` (Proposition 6.5), commutative `K`-algebra `TwistedHadamardAlgebra` (`H(σ)`), and noncommutative `GaloisField 2 2` Frobenius witnesses.

## Formalization Notes

- **Typographical scope normalizations**: In Section 3.1, Proposition 3.4 and Corollary 3.5 print `f ∈ K[T; σ]` where the accompanying proof and surrounding text refer to arbitrary series `f ∈ K[[T; σ]]`; `isRecognizable_iff_shift_pow_mem_span` and `isRecognizable_iff_forward_recurrence` are proved for all `f : SkewSeries K σ`. In Section 4.1, the codomain of `L_f` is printed as `K[T; σ]` and immediately defined as `K`-valued (`evalDual : SkewPoly K σ →ₗ[K] K`).
- **Degree conventions at `0`**: The totalized `WithBot ℕ` degree `polyDegree` (`⊥` at `0`) and `WithBot ℤ` fraction degree `fracDegree` (`⊥` at `0`) allow `rank_eq_max_degree` and `regular_tfae` to handle `f = 0` uniformly alongside `P ≠ 0` (`seriesNatRank_eq_max_natDegree`).

Two minor statement discrepancies were also identified in Section 6.4 of *Rational twisted series* (`arXiv:2202.11131v1`). Both are local and repairable under the standing hypotheses of Section 6 (`K` a commutative field, `σ` a field automorphism of `K`), and both are accompanied by counterexamples under standard Lean axioms and sharp repaired formulations in [RegularAlgebra.lean](Papers/arxiv_2202_11131/RegularAlgebra.lean).

### 1. Regular twisted series `H(σ)` do not form a unital subring of `K[[T; σ]]`

- **Source location**: Section 6.4 (`arXiv:2202.11131v1`).
- **Source statement**: *"By a regular twisted series, we mean a rational twisted series in `K[[T; σ]]` which has a negative degree as an element of `K(T; σ)`. It follows from the properties of the degree function that the set `H(σ)` of all regular twisted series in `K[[T; σ]]` is a subring of `K[[T; σ]]`."*
- **Discrepancy**: Under the standard algebraic and Lean convention that a subring contains the multiplicative identity `1`, the element `1 ∈ K[[T; σ]]` has degree `0` in `K(T; σ)` (`fracDegree 1 = 0`), not `< 0`, so `1 ∉ H(σ)` for every field `K` and automorphism `σ`.
- **Lean counterexamples**:
  - `Papers.arxiv_2202_11131.one_notMem_regularSeries`: proves `¬ IsRegularSeries (1 : SkewSeries K (σ : K →+* K))` for any `[Field K]` and `σ : K ≃+* K`.
  - `Papers.arxiv_2202_11131.not_exists_subring_regularSeries`: proves `¬ ∃ S : Subring (SkewSeries K (σ : K →+* K)), (S : Set _) = {f | IsRegularSeries f}`.
  - `Papers.arxiv_2202_11131.one_notMem_regularNonUnitalSubring_gf4`: concrete noncommutative witness over `GaloisField 2 2` equipped with the Frobenius automorphism `gf4FrobeniusEquiv`.
- **Repair**: `H(σ)` is a non-unital subring (and `K`-vector subspace) of `K[[T; σ]]`, formalized as `Papers.arxiv_2202_11131.regularNonUnitalSubring` (together with `isRegularSeries_smul_left` and `isRegularSeries_smul_right`). Under the Hadamard product `⊙` in Section 6.5, `H(σ)` forms a unital commutative `K`-algebra `Papers.arxiv_2202_11131.TwistedHadamardAlgebra` whose multiplicative unit is `(1 - T)⁻¹ = ∑_{n ≥ 0} T^n` (`geomOne`), not `1 ∈ K[[T; σ]]`.

### 2. Missing rationality assumption in Lemma 6.4 item (iii)

- **Source location**: Section 6.4, Lemma 6.4 (`arXiv:2202.11131v1`).
- **Source statement**: For an arbitrary twisted series `f ∈ K[[T; σ]]`, Lemma 6.4 asserts the equivalence of:
  - `(i)` `f ∈ H(σ)`;
  - `(ii)` the minimal twisted polynomial of `f` has a nonzero constant term;
  - `(iii)` for any reduced `σ`-linear representation `(X, A, Y)` of `f`, the matrix `A` is invertible;
  - `(iv)` there exists a `σ`-linear representation `(X, A, Y)` of `f` such that `A` is invertible.
- **Discrepancy**: For a non-rational series `f ∈ K[[T; σ]]`, `(i)` fails by definition and `(iv)` fails by Theorem 3.9 (and `(ii)` implicitly presupposes the existence of a minimal twisted polynomial, which holds iff `f` is rational). By contrast, if `(iii)` is read literally as a universal statement over all reduced `σ`-linear representations of `f` without first assuming that `f` is rational, then `(iii)` holds vacuously for every non-rational `f` because `f` has no `σ`-linear representations at all.
- **Lean counterexamples**:
  - `Papers.arxiv_2202_11131.factorialSeries`: the non-rational twisted series `∑_{n ≥ 0} n! T^n ∈ ℚ[[T; RingHom.id ℚ]]` (`Papers.arxiv_2202_11131.not_isRational_factorialSeries`).
  - `Papers.arxiv_2202_11131.vacuous_forall_reduced_unit_factorialSeries`: proves `∀ (m : ℕ) (R : SigmaLinearRep (RingHom.id ℚ) m), IsReduced R factorialSeries → IsUnit R.A`.
  - `Papers.arxiv_2202_11131.not_isRegularSeries_factorialSeries` and `Papers.arxiv_2202_11131.not_characRegular_unguarded_item_iii`: prove `¬ IsRegularSeries (σ := RingEquiv.refl ℚ) factorialSeries` and refute the unguarded implication `(iii) → (i)` over `(ℚ, RingEquiv.refl ℚ)`.
- **Repair**: Guarding item `(iii)` with `IsRational f` (and phrasing item `(ii)` existentially as `∃ R, IsMinimalTwistedPoly f R ∧ R.coeff 0 ≠ 0`) makes all four conditions equivalent; this is formalized in `Papers.arxiv_2202_11131.regular_tfae`, `Papers.arxiv_2202_11131.isRegularSeries_iff_minPoly_coeff_zero_ne_zero`, and `Papers.arxiv_2202_11131.isRegularSeries_iff_forall_isReduced_isUnit`.
