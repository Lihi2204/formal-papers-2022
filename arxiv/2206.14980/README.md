# On the Image of an Affine Subspace Under the Inverse Function Within a Finite Field

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikolay Kolomeec and Denis Bykov, *On the image of an affine subspace under the inverse function within a finite field* (`arXiv:2206.14980v1`).

## Formalization Notes

The notes below record verified mathematical discrepancies and typos found while formalizing
Nikolay Kolomeec and Denis Bykov, *On the image of an affine subspace under the inverse function
within a finite field*, `main.tex` (`arXiv:2206.14980v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Section 1, APN vs. $2$-dimensional affine subspaces (`main.tex:163`, `arXiv:2206.14980v1`)**:
   - **Original text**: *"At the same time, if $f(U)$ is not an affine subspace for any $2$-dimensional affine subspace $U$ of $\mathbb{F}_{2^n}$, then $f$ is an APN function. Moreover, only APN functions satisfy this property."*
   - **Issue (missing injectivity hypothesis on the converse)**: While the forward criterion holds unconditionally (`Papers.arxiv_2206_14980.isAPN_of_not_affine_image_isFlatOfDim_two`), the converse fails for non-injective APN functions because a $2$-dimensional affine subspace can collapse onto a $1$-dimensional affine subspace of size $2$.
   - **Counterexample**: `Papers.arxiv_2206_14980.apn_two_flat_converse_counterexample` proves that over $\mathbb{F}_{2^4}$ (`GaloisField 2 4`), the function $f(x) = x^3$ is APN (`FiniteField.isAPN_cube`), yet maps the $2$-dimensional affine subspace $U = \mathbb{F}_{2^2}$ (`2 < |U| = 4 < 16`) onto the $1$-dimensional affine subspace $\{0, 1\}$.
   - **Formalization**: Assuming `Function.Injective f`, the equivalence holds (`Papers.arxiv_2206_14980.not_affine_image_isFlatOfDim_two_iff_isAPN_of_injective`), and unconditionally an APN function never maps a $2$-flat onto a $2$-flat (`Papers.arxiv_2206_14980.not_twoFlat_image_isFlatOfDim_two_of_isAPN`).

2. **Section 3, Corollary 1 (`main.tex:317-323`, `arXiv:2206.14980v1`)**:
   - **Original text**: *"Let $A: \mathbb{F}_{p^n} \to \mathbb{F}_{p^n}$ be invertible linear transformation, $b \in \mathbb{F}_{p^n}^*$. Then the transformation $A' : \mathbb{F}_{p^n} \to \mathbb{F}_{p^n}$ such that $A'(x) = \alpha \beta A(x)$, where $\alpha \in \mathcal{S}(\mathbb{F}_{p^n})$ and $\beta = (b^{-1} A(b^{-1}))^{-1}$, together with $b$ satisfy the conditions of Theorem 3."*
   - **Issue (vacuous $\alpha = 0 \in \mathcal{S}(\mathbb{F}_p)$ when $n = 1$)**: When $[F : \mathbb{F}_p] = 1$, there are no proper subfields ($k \mid 1, k < 1$), so $0 \in \mathcal{S}(\mathbb{F}_p)$ holds vacuously. Selecting $\alpha = 0$ yields $A' = 0$, which is not invertible and thus violates the invertibility hypothesis of Theorem 3.
   - **Counterexample**: `Papers.arxiv_2206_14980.corollary1_counterexample_finrank_one` exhibits `ZMod 2` with $A = \mathrm{id}$, $b = 1$, and $\alpha = 0 \in \mathcal{S}(\mathbb{F}_2)$, giving `rescaledLinearMap A b α = 0` and `¬ Function.Bijective (rescaledLinearMap A b α)`.
   - **Formalization**: Requiring either $\alpha \neq 0$ (`Papers.arxiv_2206_14980.corollary_rescaled_no_nontrivial_invariant`) or $1 < [F : \mathbb{F}_p]$ (`Papers.arxiv_2206_14980.corollary_rescaled_no_nontrivial_invariant_of_one_lt_finrank`, which implies $\alpha \neq 0$ via `ne_zero_of_mem_properSubfieldCompl`) restores invertibility of `rescaledLinearEquiv` and Theorem 3.

3. **Section 3, Proof of Theorem 4 (`main.tex:359`, `arXiv:2206.14980v1`, minor proof typo)**:
   - **Original text**: *"Let $q = b^{-1}$. Then, $1 + (\alpha b^{-2}) x \in K$ for any $x \in K$. In other words, $U = b^{-1} K$ is invariant."*
   - **Issue**: Earlier in the same paragraph (`main.tex:355`), the proof sets $U = q^{-1} K$, so taking $q = b^{-1}$ yields $U = (b^{-1})^{-1} K = b K$, not $b^{-1} K$. Indeed, $\sigma_{\alpha, b}(b x) = b (1 + \alpha b^{-2} \sigma(x)) \in b K$ when $\alpha b^{-2} \in K$, whereas $b^{-1} K$ need not be invariant when $b^2 \notin K$. Theorem 4's statement is unaffected; the formalization proves invariance of `b • (K : Set F)` in `Papers.arxiv_2206_14980.mapsTo_sigmaScalar_smulSet_subfield` and `Papers.arxiv_2206_14980.exists_proper_invariant_affineSubspace_of_not_mem_properSubfieldCompl`.

4. **Section 3, Composite-degree linear-subspace remark (`main.tex:452`, `arXiv:2206.14980v1`)**:
   - **Original text**: *"Also, if $n$ is not prime, there always exists a linear subspace $L \neq \mathbb{F}_{p^n}$ such that $\sigma_{\alpha, b}(u + L) = v + L$ for some $u,v \in \mathbb{F}_{p^n}$."*
   - **Issue (missing condition for nontrivial proper subspaces when $p \neq 2$ and $n = 2^m$)**: If the trivial subspace $L = \{0\}$ is allowed, then $\sigma_{\alpha, b}(u + \{0\}) = \sigma_{\alpha, b}(u) + \{0\}$ holds for every $n \ge 1$, including primes (`Papers.arxiv_2206_14980.image_sigmaScalar_bot`). For nontrivial proper linear subspaces $L \neq \bot, \top$ (with composite $n > 1$ and $\alpha \neq 0$), such $L$ and $u, v \in \mathbb{F}_{p^n}$ exist if and only if $p = 2$, or $\alpha$ is a square in $\mathbb{F}_{p^n}$, or $n$ is not a power of $2$ (`Papers.arxiv_2206_14980.exists_submodule_image_sigmaScalar_vaddSet_iff_of_composite`). When $p$ is odd, $n = 2^m$ ($m \ge 2$), and $\alpha$ is a non-square, every proper subfield $\mathbb{F}_{p^k}$ has even quotient degree $n / k$, so $\alpha q^{-2}$ can never lie in $\mathbb{F}_{p^k}$.
   - **Counterexample**: `Papers.arxiv_2206_14980.sigmaScalar_composite_counterexample_galoisField_three_four` proves that over $\mathbb{F}_{3^4}$ (`GaloisField 3 4`, composite $n = 4 > 1$), for any non-square $\alpha \in \mathbb{F}_{3^4}^\times$ and $b = 1$, no nontrivial proper linear subspace $L \neq \bot, \top$ and $u, v \in \mathbb{F}_{3^4}$ satisfy $\sigma_{\alpha, b}(u + L) = v + L$.
   - **Formalization**: `Papers.arxiv_2206_14980.exists_submodule_image_sigmaScalar_vaddSet_iff_of_composite` gives the exact necessary and sufficient condition `p = 2 ∨ IsSquare α ∨ ¬ ∃ m, n = 2 ^ m`, while `exists_submodule_image_sigmaScalar_vaddSet_of_eq_sq` and `exists_submodule_image_sigmaScalar_vaddSet_char_two` establish the unconditional sufficient cases ($p = 2$ or $\alpha = q^2$).

## Source & Attribution

- **Title**: *On the image of an affine subspace under the inverse function within a finite field*
- **Author(s)**: Nikolay Kolomeec, Denis Bykov
- **Copyright**: Copyright © 2022 Nikolay Kolomeec, Denis Bykov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.14980 (`arXiv:2206.14980v1`); arXiv cs.CR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all four sections of `arXiv:2206.14980v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems, stated on canonical Mathlib, TauCeti, and PaperLib carriers (`Submodule (ZMod p) F`, `AddSubgroup F`, `AffineSubspace (ZMod p) F`, `AffineSubspace.IsFlatOfDim`, `Set.MapsTo`, `Algebra.trace`, `IntermediateField.frobeniusPow`, `Function.IsAPN`, and `DivisionRing.hua_identity`):

1. **Preliminaries and Affine Subspaces Mapped to Affine Subspaces by Inversion (Sections 1–2)**:
   - Let $\mathbb{F}_{p^n}$ be a finite field of prime characteristic $p$ and $\sigma : \mathbb{F}_{p^n} \to \mathbb{F}_{p^n}$ be totalized inversion (`sigmaInv`, with $\sigma(0) = 0$). Additive subgroups coincide with $\mathbb{F}_p$-submodules (`addSubgroupOrderIsoSubmodule`), and every subset of size $1$, size $2$ (for $p = 2$), or $|\mathbb{F}_{p^n}|$ is an affine $\mathbb{F}_p$-subspace (`isFlatOfDim_zero_of_natCard_eq_one`, `isFlatOfDim_one_of_natCard_eq_two`, `affineSpan_eq_top_of_natCard_eq`).
   - **Lemma 1 (`lemma_linersum0`)**: Every finite `W : Submodule (ZMod p) F` with $|W| > 2$ satisfies $\sum_{x \in W} x = 0$, and every `U : AffineSubspace (ZMod p) F` with $|U| > 2$ satisfies $\sum_{y \in U} y = 0$ (`sum_affineSubspace_eq_zero`).
   - **Theorem 1 (`th_noaffine`)**: If `U : AffineSubspace (ZMod p) F` has $|U| > 2$ and $\sigma(U)$ is also an affine $\mathbb{F}_p$-subspace, then $U$ is a linear $\mathbb{F}_p$-subspace.
   - **Lemma 2 (`lemma_a2b`)**: Using `DivisionRing.hua_identity`, if $W$ and $\sigma(W)$ are `Submodule (ZMod p) F` carriers, then $a^2 \sigma(b) \in W$ for all $a, b \in W$.
   - **Theorem 2 (`th_stableSubspaces`, `th_stableSubspaces_subfield`, `th_stableSubspaces_galoisField`)**: For `U : AffineSubspace (ZMod p) F` with $|U| > 2$, $\sigma(U)$ is an affine $\mathbb{F}_p$-subspace iff $(U : \mathrm{Set}\ F) = q \mathbb{F}_{p^k}$ for some $k \mid [F : \mathbb{F}_p]$ and $q \in F^\times$.
   - **APN Properties & Remark 1 (`isAPN_sigmaInv`, `remark_apn_prime_finrank`)**: For $p = 2$ and odd $n$, $\sigma$ satisfies `Function.IsAPN`, and for prime $n > 2$ maps every nontrivial affine $\mathbb{F}_2$-subspace ($2 < |U| < 2^n$) to a non-affine set. The $2$-flat APN criterion holds unconditionally in the forward direction (`isAPN_of_not_affine_image_isFlatOfDim_two`) and iff under injectivity (`not_affine_image_isFlatOfDim_two_iff_isAPN_of_injective`); `apn_two_flat_converse_counterexample` refutes the unqualified converse via $x \mapsto x^3$ on $\mathbb{F}_{2^4}$ (see `## Formalization Notes`).

2. **Functions Without Invariant Affine Subspaces (Section 3)**:
   - For $A : F \simeq_{\mathbb{F}_p} F$ and $b \in F^\times$, let $\sigma_{A,b}(x) = A(\sigma(x)) + b$ (`sigmaAffine`) and let $\mathcal{S}(F)$ (`properSubfieldCompl p F`) be the complement of all proper subfields $\mathbb{F}_{p^k}$ ($k \mid n, k < n$), characterized by $x^{p^k} \neq x$ (`mem_properSubfieldCompl_iff_pow_ne_self`, Remark 3) and always nonempty (`properSubfieldCompl_nonempty`).
   - **Theorem 3 (`th_invatiantSuffCondition`) & Remark 2 (`remark_invatiantSuffCondition`, `th_invatiantSuffCondition_of_sigmaAffine_mem`)**: If $b^{-1} A(b^{-1}) \in \mathcal{S}(F)$ (equivalently $b^{-1} \sigma_{A,b}(b) \in \mathcal{S}(F)$), then $\sigma_{A,b}$ has no invariant `U : AffineSubspace (ZMod p) F` with $2 < |U| < |F|$.
   - **Corollary 1 (`rescaledLinearEquiv`, `corollary_rescaled_no_nontrivial_invariant`, `corollary_rescaled_no_nontrivial_invariant_of_one_lt_finrank`)**: Rescaling $A$ by $\alpha (b^{-1} A(b^{-1}))^{-1}$ with $\alpha \in \mathcal{S}(F) \setminus \{0\}$ (automatic when $[F : \mathbb{F}_p] > 1$) yields an invertible $A'$ satisfying Theorem 3; `corollary1_counterexample_finrank_one` exhibits $\alpha = 0 \in \mathcal{S}(\mathbb{F}_2)$ when $n = 1$ (see `## Formalization Notes`).
   - **Small-Cardinality Criteria**: Characterizes $0$-dimensional (`mapsTo_isFlatOfDim_zero_sigmaAffine_iff`) and $2$-element (`affineSubspace_pair_mapsTo_sigmaAffine_iff`) invariant affine subspaces.
   - **Theorem 4 (`th_invAlphaB_two`, `th_invAlphaB_ne_two`, `th_invAlphaB`)**: For $\alpha, b \in F^\times$, every nonempty invariant `U : AffineSubspace (ZMod p) F` of $\sigma_{\alpha, b}(x) = \alpha \sigma(x) + b$ (`sigmaScalar`) equals `⊤` iff $\alpha b^{-2} \in M_2 = \{x \in \mathcal{S}(K) : \mathrm{tr}(x) = 1\}$ when $p = 2$, and $\alpha b^{-2} + 4^{-1} \in M_p = \{x \in \mathcal{S}(F) : \forall y \in F,\ x \neq y^2\}$ when $p \neq 2$.
   - **Remark 4 & Composite-Degree Criterion**: `natCard_trace_eq_one`, `two_mul_natCard_not_isSquare`, `natCard_properSubfieldCompl_compl_lt`, `setM2_nonempty`, `setMp_nonempty`, and `exists_sigmaScalar_no_proper_invariant_affineSubspace` prove nonemptiness of $M_2$ and $M_p$. `exists_submodule_image_sigmaScalar_vaddSet_iff_of_composite` gives the sharp criterion ($p = 2$, $\alpha$ a square, or $n$ not a power of $2$) for nontrivial proper $L$ with $\sigma_{\alpha, b}(u + L) = v + L$, while `sigmaScalar_composite_counterexample_galoisField_three_four` refutes the unqualified composite-$n$ claim on $\mathbb{F}_{3^4}$ (see `## Formalization Notes`).

3. **Invariant Affine Subspaces of the AES S-box (Section 4)**:
   - Formalizes the AES field $\mathbb{F}_{2^8} = \mathbb{F}_2[x]/(x^8 + x^4 + x^3 + x + 1)$ (`AesField`, `irreducible_aesModPoly`), FIPS 197 linear equivalence $A$ (`aesLinearEquiv`), $b = \mathtt{0x63}$ (`aesB`), and AES S-box $S = \sigma_{A,b}$ (`aesSbox`).
   - Proves $S(b) = \mathtt{0xFB}$ (`aesSbox_aesB`), $t = b^{-1} S(b) = \mathtt{0xC8} \in \mathcal{S}(\mathbb{F}_{2^8})$ (`aesT_mem_properSubfieldCompl`), absence of nontrivial invariant affine subspaces $2 < |U| < 256$ (`aesSbox_no_nontrivial_invariant_affineSubspace`), absence of fixed points (`aesSbox_ne_self`) and $0$-dimensional invariant affine subspaces (`aesSbox_no_dim_zero_invariant_affineSubspace`), and the $1$-dimensional invariant affine subspace `aesInvariantPair` $= \{\mathtt{0x73}, \mathtt{0x8F}\}$ (`isFlatOfDim_aesInvariantPair`, `mapsTo_aesSbox_aesInvariantPair`, `isFlatOfDim_one_of_mapsTo_aesSbox_of_ne_top`).

Verified mathematical discrepancies and adjusted formulations are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 & Shared Bridges | `Papers.arxiv_2206_14980.Defs` | `sigmaInv`, `addSubgroupOrderIsoSubmodule`, `isFlatOfDim_zero_of_natCard_eq_one`, `isFlatOfDim_one_of_natCard_eq_two`, `affineSpan_eq_top_of_natCard_eq`, `AreAffinelyEquivalent`, `sigmaAffine` |
| Section 2: Subspaces mapped to subspaces | `Papers.arxiv_2206_14980.StableSubspaces` | `lemma_linersum0`, `sum_affineSubspace_eq_zero`, `eq_solutionsFromU`, `noaffinePoly`, `th_noaffine`, `lemma_a2b`, `th_stableSubspaces`, `th_stableSubspaces_subfield`, `th_stableSubspaces_galoisField` |
| Section 1 & Remark 1: APN & $2$-flats | `Papers.arxiv_2206_14980.ApnFlats` | `isAPN_sigmaInv`, `remark_apn_prime_finrank`, `isAPN_of_not_affine_image_isFlatOfDim_two`, `not_twoFlat_image_isFlatOfDim_two_of_isAPN`, `not_affine_image_isFlatOfDim_two_iff_isAPN_of_injective`, `apn_two_flat_converse_counterexample` |
| Section 3 (Part 1): $\mathcal{S}(F)$, Thm 3, Cor 1 | `Papers.arxiv_2206_14980.InvariantSubspaces` | `properSubfieldCompl`, `mem_properSubfieldCompl_iff_pow_ne_self`, `th_invatiantSuffCondition`, `remark_invatiantSuffCondition`, `rescaledLinearEquiv`, `corollary_rescaled_no_nontrivial_invariant`, `corollary1_counterexample_finrank_one`, `mapsTo_isFlatOfDim_zero_sigmaAffine_iff`, `affineSubspace_pair_mapsTo_sigmaAffine_iff` |
| Section 3 (Part 2): $\sigma_{\alpha, b}$ & Thm 4 | `Papers.arxiv_2206_14980.ScalarInversion` | `sigmaScalar`, `setM2`, `setMp`, `th_invAlphaB_two`, `th_invAlphaB_ne_two`, `th_invAlphaB` |
| Section 3 (Remark 4): Cardinalities & nonemptiness | `Papers.arxiv_2206_14980.ScalarInversionBounds` | `natCard_trace_eq_one`, `two_mul_natCard_not_isSquare`, `natCard_properSubfieldCompl_compl_lt`, `setM2_nonempty`, `setMp_nonempty`, `exists_sigmaScalar_no_proper_invariant_affineSubspace` |
| Section 3 (`main.tex:452`): Composite-degree criterion | `Papers.arxiv_2206_14980.CompositeInversion` | `image_sigmaScalar_frobeniusPow`, `exists_submodule_image_sigmaScalar_vaddSet_of_eq_sq`, `exists_submodule_image_sigmaScalar_vaddSet_char_two`, `image_sigmaScalar_bot`, `exists_submodule_image_sigmaScalar_vaddSet_iff_of_composite`, `sigmaScalar_composite_counterexample_galoisField_three_four` |
| Section 4 (Part 1): AES field & S-box setup | `Papers.arxiv_2206_14980.AesField` | `aesModPoly`, `irreducible_aesModPoly`, `AesField`, `aesBasis`, `aesCoordEquiv`, `aesLinearEquiv`, `aesB`, `aesSbox`, `aesSbox_bijective` |
| Section 4 (Part 2): AES invariant subspaces | `Papers.arxiv_2206_14980.AesSbox` | `aesSbox_aesB`, `inv_aesB_mul_aesSbox_aesB`, `aesT_mem_properSubfieldCompl`, `aesSbox_no_nontrivial_invariant_affineSubspace`, `aesSbox_ne_self`, `aesSbox_no_dim_zero_invariant_affineSubspace`, `aesInvariantPair`, `mapsTo_aesSbox_aesInvariantPair`, `isFlatOfDim_one_of_mapsTo_aesSbox_of_ne_top` |
| Umbrella | `Papers.arxiv_2206_14980` | Re-exports all nine modules |
