# Fixed Product Preserving Mappings on Banach Algebras (`arXiv:2201.12912`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of Hayden Julius, *Fixed product preserving mappings on Banach algebras* (`arXiv:2201.12912v2`, `main2.tex` and `intro.tex`).

## Formalization Notes

The notes below document four points where a statement or example in the source preprint requires a hypothesis refinement or correction—each accompanied by its source location, mathematical explanation, compiled Lean 4 counterexample satisfying all stated hypotheses, and repaired theorem—followed by three proof gaps resolved without modifying theorem statements.

---

### Note 1: Unguarded additive Hilbert-space claim

1. **Source location**: `main2.tex`, lines 95–96 (remark following the proof of Proposition 2.1).
2. **Counterexample explanation**: The text asserts that if $H_1, H_2$ are infinite-dimensional complex Hilbert spaces and $\phi : \mathcal{B}(H_1) \to \mathcal{B}(H_2)$ is a bijective **additive** map preserving products at a finite-rank operator $C$, then $\phi(T) = \alpha U T U^{-1}$ for a nonzero scalar $\alpha \in \mathbb{C}$ and an invertible bounded linear operator $U : H_1 \to H_2$. Because $\phi$ is only assumed additive rather than $\mathbb{C}$-linear (and complex conjugation of coordinates preserves addition and operator composition without $\mathbb{C}$-linearity), on $H_1 = H_2 = \ell^2(\mathbb{N}, \mathbb{C})$ the entrywise complex-conjugation automorphism $\phi(T) = K \circ T \circ K$ (where $(Kx)_n = \overline{x_n}$) is bijective, additive, and multiplicative, hence preserves fixed products at any nonzero rank-one projection $C$, yet sends $i I$ to $-i I$. Any representation $\phi(T) = \alpha U T U^{-1}$ gives $\phi(I) = I \implies \alpha = 1$, forcing $-i I = \phi(i I) = i U I U^{-1} = i I$, a contradiction.
3. **Lean 4 counterexample and formalization**: [`Papers.arxiv_2201_12912.erratum_hilbert_additive_conj_counterexample`](Papers/arxiv_2201_12912/FiniteRank.lean) proves existence of an additive bijection $\phi : \mathcal{B}(\ell^2) \to_+ \mathcal{B}(\ell^2)$ preserving fixed products at a nonzero finite-rank operator $C \ne 0$ that is not of the form $T \mapsto \alpha \cdot U T U^{-1}$ for any $\alpha \in \mathbb{C}$ and $U \in \mathcal{B}(\ell^2)^\times$.
4. **Amended sharp theorem**: [`Papers.arxiv_2201_12912.thm_two_two_eidelheit`](Papers/arxiv_2201_12912/FiniteRank.lean) restores $\mathbb{C}$-linearity of $\phi$ (for arbitrary infinite-dimensional complex Banach spaces $X, Y$), yielding $\alpha \in \mathbb{C}^\times$ and $U : X \simeq_L[\mathbb{C}] Y$ such that $\phi(T) = \alpha \cdot (U \circ T \circ U^{-1})$ and $D = \alpha \cdot \phi(C)$.

---

### Note 2: Missing infinite-dimensionality in Corollary 2.3

1. **Source location**: `main2.tex`, Corollary 2.3, lines 113–115.
2. **Counterexample explanation**: Corollary 2.3 omits the hypothesis that $X$ is infinite-dimensional, stating unconditionally for any $X$ that if $\mathcal{S} \subseteq \mathcal{B}(X)$ is a unital subalgebra containing the finite-rank ideal $\mathcal{F}(X)$, $\mathcal{A}$ is a prime unital algebra, and $\phi : \mathcal{S} \to \mathcal{A}$ is a bijective linear map preserving products at a finite-rank operator $C \in \mathcal{S}$, then $\phi$ is a scalar multiple of an algebra homomorphism. On finite-dimensional $X = \mathbb{C}^2$ with $\mathcal{S} = \mathcal{A} = \mathcal{B}(X) \cong M_2(\mathbb{C})$ (which is prime and satisfies $\mathcal{F}(X) = \mathcal{B}(X) \subseteq \mathcal{S}$), the identity $C = I$ has finite rank, and the $\mathbb{C}$-linear transpose map $\phi(T) = T^\top$ is bijective and satisfies $AB = I \implies BA = I \implies \phi(A)\phi(B) = (BA)^\top = I$, yet $\phi$ is an anti-homomorphism and cannot factor as $\alpha \Phi$ for any scalar $\alpha \in \mathbb{C}$ and algebra homomorphism $\Phi : \mathcal{S} \to \mathcal{A}$.
3. **Lean 4 counterexample and formalization**: [`Papers.arxiv_2201_12912.erratum_cor_two_three_finite_dim_counterexample`](Papers/arxiv_2201_12912/FiniteRank.lean) constructs $X = \mathrm{Fin}\,2 \to \mathbb{C}$, $S = \top$, $A = \mathcal{B}(X)$, $C = D = 1$, and $\phi(T) = T^\top$, proving all remaining hypotheses of Corollary 2.3 and giving a counterexample to $\exists \alpha\,\Phi,\, \forall T,\, \phi(T) = \alpha \cdot \Phi(T)$.
4. **Amended sharp theorem**: [`Papers.arxiv_2201_12912.cor_two_three`](Papers/arxiv_2201_12912/FiniteRank.lean) restores `(hinf : ¬ FiniteDimensional ℂ X)`.

---

### Note 3: Annihilator triviality vs. invertibility in Proposition 3.1(2)–(3)

1. **Source location**: `main2.tex`, Proposition 3.1, statement lines 130–131 and proof line 141.
2. **Counterexample explanation**: Proposition 3.1(2)–(3) asserts for arbitrary unital algebras $\mathcal{A}, \mathcal{B}$ that if $\phi : \mathcal{A} \to \mathcal{B}$ is injective linear preserving fixed products at $(c, d)$ and $d$ is left- (resp. right-, resp. two-sided) invertible, then $c$ is left- (resp. right-, resp. two-sided) invertible. The proof in line 141 equates trivial right annihilator $\mathrm{ann}_r(c) = 0$ with left-invertibility of $c$ (and $\mathrm{ann}_\ell(c) = 0$ with right-invertibility). In infinite dimensions, trivial annihilators only characterize left-/right-regularity (non-zero-divisor behavior), not one- or two-sided invertibility:
   - Even in the commutative complex Banach algebra $C([0,1], \mathbb{C})$ with dense unit group, $c(x) = x$ has $\mathrm{ann}_\ell(c) = \mathrm{ann}_r(c) = 0$ yet fails left-, right-, and two-sided invertibility.
   - The canonical injective $\mathbb{C}$-algebra homomorphism $\mathbb{C}[X] \hookrightarrow \mathbb{C}(X)$ preserves products at $(X, X)$ with $X$ invertible in $\mathbb{C}(X)$, while $X$ is not left-, right-, or two-sided invertible in $\mathbb{C}[X]$.
   - Even for an isometric unital $\mathbb{C}$-algebra embedding between complex Banach algebras $\ell^1(\mathbb{N}, \mathbb{C}) \hookrightarrow \ell^1(\mathbb{Z}, \mathbb{C})$, the image of the unilateral shift $\delta_1$ is invertible in $\ell^1(\mathbb{Z}, \mathbb{C})$, yet $\delta_1$ is not left-, right-, or two-sided invertible in $\ell^1(\mathbb{N}, \mathbb{C})$.
3. **Lean 4 counterexample and formalization**:
   - [`Papers.arxiv_2201_12912.erratum_prop_three_one_regular_not_unit_counterexample`](Papers/arxiv_2201_12912/Connect.lean) (trivial annihilators without invertibility in $C([0, 1], \mathbb{C})$);
   - [`Papers.arxiv_2201_12912.erratum_prop_three_one_alg_counterexample`](Papers/arxiv_2201_12912/Connect.lean) (algebraic embedding $\mathbb{C}[X] \hookrightarrow \mathbb{C}(X)$);
   - [`Papers.arxiv_2201_12912.erratum_prop_three_one_banach_counterexample`](Papers/arxiv_2201_12912/Connect.lean) (isometric Banach algebra embedding $\ell^1(\mathbb{N}, \mathbb{C}) \hookrightarrow \ell^1(\mathbb{Z}, \mathbb{C})$).
4. **Amended sharp theorems**:
   - [`Papers.arxiv_2201_12912.prop_three_one_isRegular`](Papers/arxiv_2201_12912/Connect.lean): faithful unconditional replacement proving `IsLeftRegular c ∧ rightAnnihilatorSubmodule 𝕜 c = ⊥` (resp. right-regular / left annihilator, and both when `IsUnit d`).
   - [`Papers.arxiv_2201_12912.prop_three_one_finiteDim`](Papers/arxiv_2201_12912/Connect.lean): restores `[FiniteDimensional 𝕜 A]`, yielding left-, right-, and two-sided invertibility of $c$.
   - [`Papers.arxiv_2201_12912.prop_three_one_banach_bijective`](Papers/arxiv_2201_12912/Connect.lean) and [`Papers.arxiv_2201_12912.isUnit_of_bijective_isFixedProductPreserving_isUnit`](Papers/arxiv_2201_12912/Invertible.lean): restore completeness of $A$ and bijectivity of $\phi$, giving `IsUnit c` from `IsUnit d`.

---

### Note 4: Non-density of units in real `C([0, 1], ℝ)`

1. **Source location**: `main2.tex`, line 214 (non-injective $C[0,1]$ example at the end of Section 3).
2. **Counterexample explanation**: Line 214 chooses the **real** Banach algebra $\mathcal{A} = C([0,1], \mathbb{R})$ and claims that its invertible elements (the nowhere-vanishing continuous real functions) are norm-dense. By the intermediate value theorem, every nowhere-vanishing real function on $[0,1]$ keeps constant sign and thus lies at sup-norm distance $\ge \frac{1}{2}$ from $f(x) = x - \frac{1}{2}$, so the unit group of $C([0,1], \mathbb{R})$ is not norm-dense and its topological stable rank is $2$. Over $\mathbb{C}$, $C([0,1], \mathbb{C})$ has topological stable rank $1$ and norm-dense unit group (`ContinuousMap.dense_isUnit_Icc_complex`), and the exact same half-shift formula $\phi(f)(x) = f(x/2)$ establishes every claim of the example.
3. **Lean 4 counterexample and formalization**: [`Papers.arxiv_2201_12912.erratum_continuousMap_real_not_dense_isUnit`](Papers/arxiv_2201_12912/Connect.lean) proves `¬ Dense {f : C(Set.Icc (0 : ℝ) 1, ℝ) | IsUnit f} ∧ Ring.topologicalStableRank C(Set.Icc (0 : ℝ) 1, ℝ) = 2`.
4. **Amended sharp counterexample**: [`Papers.arxiv_2201_12912.c01_complex_half_shift_counterexample`](Papers/arxiv_2201_12912/Connect.lean) realizes the surjective continuous unital endomorphism $\phi(f)(x) = f(x/2)$ on complex $C([0,1], \mathbb{C})$, verifying norm-density of units, characterization $\ker \phi = \{f : f|_{[0, 1/2]} = 0\}$, and counterexamples $(c_1, 0)$ with $c_1 \ne 0$ and $(c_2, 1)$ with $\neg \mathrm{IsUnit}(c_2)$.

---

### Proof Gaps Repaired Without Modifying Theorem Statements

1. **Unclosed ranges and `I_{\ker(Q)}` in Proposition 2.1 (`main2.tex:67, 80–92`)**: The source proof assumes $\mathrm{im}(P)$ is closed in $\ker(Q)$ and decomposes $\ker(Q)$ using an undefined operator $I_{\ker(Q)} - E$ without checking bounded extension or annihilator orthogonality on $\mathrm{im}((I - E)P)$. [`Papers.arxiv_2201_12912.prop_two_one_subalgebra`](Papers/arxiv_2201_12912/FiniteRank.lean) repairs this unconditionally by branching cleanly on finite-dimensionality of `range P` and `ker Q` and using ambient finite-rank projections in `X`.
2. **Invalid citations of Proposition 3.1(3) in Theorems 3.3(2) and 4.1 (`main2.tex:172, 233`)**: Both proofs cite Proposition 3.1(3) to infer `IsUnit c` from `IsUnit d` in infinite-dimensional Banach algebras. We bypass this gap by proving `IsUnit (φ 1)`, the Hua-type inverse identity `φ (Ring.inverse x) = φ 1 * Ring.inverse (φ x) * φ 1`, strong invertibility preservation, and the Jordan homomorphism property unconditionally without assuming `IsUnit c`, bijectivity of `φ`, or a norm/completeness on `B`, and then deriving `IsUnit c` under bijectivity in [`Papers.arxiv_2201_12912.isUnit_of_bijective_isFixedProductPreserving_isUnit`](Papers/arxiv_2201_12912/Invertible.lean), which supplies the unit extraction for both [`Papers.arxiv_2201_12912.thm_three_three_part2`](Papers/arxiv_2201_12912/Connect.lean) and [`Papers.arxiv_2201_12912.thm_four_one_part1`](Papers/arxiv_2201_12912/Invertible.lean).
3. **Unnecessary continuity claim in Theorem 4.1(2)–(3) (`main2.tex:273`)**: Line 273 asserts that $z^{-1} \phi$ is continuous even though Theorem 4.1 assumes only bijective $\mathbb{C}$-linearity. [`LinearMap.map_sq_of_isStrongInvertibilityPreserving`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/BanachAlgebra/StrongInvertibility.lean) derives $f(a^2) = f(a)^2$ solely from Neumann-series scalar shifts $a + \lambda \cdot 1$ without continuity on $\phi$ or a norm/completeness assumption on $\mathcal{B}$.

## Source & Attribution

- **Title**: *Fixed product preserving mappings on Banach algebras*
- **Author(s)**: Hayden Julius
- **Copyright**: Copyright © 2022 Hayden Julius (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.12912 (`arXiv:2201.12912v2`, submitted 2022-01-30, updated 2022-05-23)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

- **Open Problems**: Julius's two open problems in Section 3 (`main2.tex:203–211`) are formalized cleanly in `Connect.lean` as universe-polymorphic `Prop` predicates [`Papers.arxiv_2201_12912.ProblemThreeFour`](Papers/arxiv_2201_12912/Connect.lean) and [`Papers.arxiv_2201_12912.ProblemThreeFive`](Papers/arxiv_2201_12912/Connect.lean), accompanied by partial unconditional cases (`thm_three_three_part1_finiteRank_operator`, `problemThreeFour_iff`) and conditional reductions (`problemThreeFive_implies_thm_three_three_part2`), without asserting any unproven conjectures as axioms.
- **Note on finite-dimensional noninvertible aside (`main2.tex:108`)**: Line 108 remarks without proof that Theorem 2.2 also holds when $X$ is finite-dimensional and $C$ is noninvertible (referencing prior $M_n(\mathbb{C})$ matrix-preserver results of Catalano–Julius and Costara cited in `intro.tex:27`); all results proved in Sections 2–4 (together with every standalone remark and both open problems) are formalized faithfully below.

## Architecture & Module Map

### Reusable `PaperLib` Infrastructure

All domain-agnostic ring-theoretic and Banach-algebraic prerequisites are provided in `PaperLib/`:

- [`PaperLib/RingTheory/SimpleRing/JordanPrime.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/SimpleRing/JordanPrime.lean): `IsFixedProductPreserving`, `IsZeroProductPreserving`, `IsStrongInvertibilityPreserving`, left/right annihilator submodules, regular-vs.-unit fixed-product lifting, Herstein–Smiley theorem (`IsJordanRingHom.mul_or_mul_swap_of_surjective_of_isPrimeRing`), and Brešar's idempotent-ideal factorization theorem (`LinearMap.isUnit_map_one_and_mem_center_and_algEquiv_of_isZeroProductPreserving`).
- [`PaperLib/Analysis/OperatorIdeal/FiniteRank.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OperatorIdeal/FiniteRank.lean): `ContinuousLinearMap.finiteRankTwoSidedIdeal`, finite rank-one sum decompositions, idempotent span of `finiteRankTwoSidedIdeal`, quotient linear independence & Hahn–Banach biorthogonal separation (`SeparatingDual.exists_strongDual_biorthogonal_eqOn_zero`), and primality/centrality of operator subalgebras containing finite-rank operators.
- [`PaperLib/Analysis/BanachAlgebra/StrongInvertibility.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/BanachAlgebra/StrongInvertibility.lean): pure-ring Hua pair identity, Neumann-series scalar-shift square preservation without continuity (`LinearMap.map_sq_of_isStrongInvertibilityPreserving`), and prime-target Herstein–Smiley classification for strong invertibility preservers.
- [`PaperLib/Analysis/BanachAlgebra/DenseUnits.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/BanachAlgebra/DenseUnits.lean): Rieffel's direct-finiteness criterion (`NormedRing.isDedekindFiniteMonoid_of_dense_isUnit`), simultaneous unit lifting along surjective continuous linear maps, density of units / topological stable rank $1$ for `C(Set.Icc a b, ℂ)` vs. rank $2$ for `C(Set.Icc a b, ℝ)`, and failure of unit density in `B(ℓ²(ℕ, ℂ))`.

### Paper Formalization (`Papers/arxiv_2201_12912/`, namespace `Papers.arxiv_2201_12912`)

- **Section 2 — Finite-Rank Operators ([`FiniteRank.lean`](Papers/arxiv_2201_12912/FiniteRank.lean))**:
  - **Proposition 2.1**: `prop_two_one` and subalgebra generalization `prop_two_one_subalgebra`.
  - **Theorem 2.2 & Eidelheit / Hilbert remarks**: `thm_two_two`, `thm_two_two_scalar`, `thm_two_two_fixedTarget` ($D = \alpha \phi(C)$), `eidelheit_algEquiv_eq_conj`, `thm_two_two_eidelheit`.
  - **Corollary 2.3**: repaired `cor_two_three` under `¬ FiniteDimensional ℂ X`.
  - **Counterexamples & joint witness**: `erratum_hilbert_additive_conj_counterexample`, `erratum_cor_two_three_finite_dim_counterexample`, and intended-domain joint witness `l2NatComplex_section2_joint_witness` on `ℓ²(ℕ, ℂ)` and a proper subalgebra `S ≠ ⊤`.
- **Section 3 — Connections & Dense-Unit Banach Algebras ([`Connect.lean`](Papers/arxiv_2201_12912/Connect.lean))**:
  - **Proposition 3.1**: `prop_three_one_part1`, unconditional `prop_three_one_isRegular`, finite-dimensional `prop_three_one_finiteDim`, bijective Banach `prop_three_one_banach_bijective`, plus three counterexamples (`erratum_prop_three_one_regular_not_unit_counterexample`, `erratum_prop_three_one_alg_counterexample`, `erratum_prop_three_one_banach_counterexample`).
  - **Rieffel & Lemma 3.2**: `rieffel_dedekindFinite_of_dense_isUnit`, `lemma_three_two`.
  - **Theorem 3.3**: `thm_three_three_part1`, surjective-only forward unit implication `thm_three_three_part2_mp`, `thm_three_three_part2`, `thm_three_three`.
  - **Open Problems & Remarks**: `remark_operatorAlgebra_lp_two_not_dense_isUnit`, `ProblemThreeFour` (`problemThreeFour_iff`, `thm_three_three_part1_finiteRank_operator`), `ProblemThreeFive` (`problemThreeFive_def`, `problemThreeFive_implies_thm_three_three_part2`), `map_ne_zero_of_isUnit_of_ne_zero`.
  - **Note 4 & joint witness**: `erratum_continuousMap_real_not_dense_isUnit`, `c01_complex_half_shift_counterexample`, and `c01_complex_section3_joint_witness` on infinite-dimensional `C([0, 1], ℂ)`.
- **Section 4 — Invertible Fixed Elements ([`Invertible.lean`](Papers/arxiv_2201_12912/Invertible.lean))**:
  - **Unconditional / pure-ring results**: `isUnit_map_one_of_isFixedProductPreserving`, `isUnit_map_c_of_isFixedProductPreserving`, `isUnit_map_units_of_isFixedProductPreserving`, `map_units_inv_of_isUnit_one_sub_of_isFixedProductPreserving`, `map_ringInverse_of_isFixedProductPreserving`, `isStrongInvertibilityPreserving_of_isFixedProductPreserving`, `isJordanRingHom_of_isFixedProductPreserving`, and `isUnit_of_bijective_isFixedProductPreserving_isUnit`.
  - **Theorem 4.1**: `thm_four_one_part1`–`thm_four_one_part4`, `thm_four_one_part4_algEquiv`, `thm_four_one`, `thm_four_one_algEquiv`.
  - **Remarks & joint witness**: `remark_invertible_noncentral_antihom_general`, `remark_invertible_noncentral_antihom_witness`, `remark_central_unit_mul_inv_eq`, and `l2NatComplex_section4_joint_witness` on `B(ℓ²(ℕ, ℂ))`.
