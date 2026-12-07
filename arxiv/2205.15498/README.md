# Hadamard Matrices Related to a Certain Series of Ternary Self-Dual Codes (`arXiv:2205.15498v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **arXiv:2205.15498v1** (*Hadamard matrices related to a certain series of ternary self-dual codes*, Makoto Araya, Masaaki Harada, and Koji Momihara; published version DOI [10.1007/s10623-022-01127-y](https://doi.org/10.1007/s10623-022-01127-y)).

All declarations in `Papers/arxiv_2205_15498/` sit strictly inside `namespace Papers.arxiv_2205_15498` and are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero megatheorems, and zero conjecture assumptions.

## Scope & Coverage

Every compiled mathematical definition, construction, lemma, proposition, and theorem in `main.tex` (`arXiv:2205.15498v1`) is formalized:

- **Section 2 (Ternary self-dual codes, `NV^{(a)}(p)`, and length-60 inequivalence)**:
  - General divisibility (`4 ∣ n`, `12 ∣ n` when containing a Hadamard row), extremality predicates, `TauCeti.tetracode` extremality, Pless symmetry codes `plessSymmetryCode`, and extended quadratic residue codes `extendedQRCode` (in `PaperLib.InformationTheory.Coding.TernarySelfDual`).
  - Construction of `nvCode p a` (`NV^{(a)}(p)`) and `nvHadamard p a` (`H_{NV^{(a)}(p)}`) for primes `p ≡ 5 (mod 8)` (`p ≡ 5 (mod 24)` and `p ≡ 13 (mod 24)`), full self-duality (`isSelfDual_nvCode`), dimension `p + 1` (`finrank_nvCode`), Eq. (4) via quartic cosets, and monomial equivalence `NV^{(1)}(p) ≅ NV^{(-1)}(p)` (`isMonomialEquivalent_nvCode_one_neg_one`, including `p = 29`).
  - **Proposition 1 (Section 2.3)**: `nebe_villar_length60_proposition`, proving `NV^{(1)}(29) ≅ NV^{(-1)}(29)` together with pairwise monomial inequivalence of `QR₆₀`, `NV₆₀ = NV^{(1)}(29)`, and `P₆₀` via an order-29 Sylow conjugacy and cyclotomic `K₂₉ = 𝔽₃[X]/(Φ₂₉)` invariant `γ = (β²⁹ + β⁻²⁹)²`.
- **Section 3 (Hadamard matrices from `NV^{(a)}(p)`)**:
  - **Theorem 2 (Section 3)**: `nvCode_contains_hadamard_weight_codewords` (for every prime `p ≡ 5 (mod 24)` and `a ∈ {1, -1}`, `NV^{(a)}(p)` contains `2(p+1)` weight-`2(p+1)` codewords forming a Hadamard matrix).
  - **Proposition 3 (Section 3)**: `isSkewHadamard_smul_nvHadamard` (`a • nvHadamard p a` is skew-Hadamard).
  - **Lemma 4 (Section 3)**: `Finset.IsDifferenceFamily.isHadamard_sdsHadamardMatrix` in `PaperLib.Combinatorics.HadamardMatrix.SupplementaryDifferenceSet` (proved for arbitrary finite abelian groups, specialized to Szekeres quartic-coset SDSs `FiniteField.isHadamard_sdsHadamardMatrix_quarticCoset`).
  - **Theorem 5 (Section 3)**: `isHadamardEquiv_nvHadamard_one_sds` and `isHadamardEquiv_nvHadamard_neg_one_sds` for all primes `p ≡ 5 (mod 8)` (covering both `ε = 1` and `ε = 3`).
  - **Proposition 6 (Section 3)**: `generatedBy_nvHadamard_eq_nvCode` (`H_{NV^{(a)}(p)}` reduced mod `3` generates `NV^{(a)}(p)`).
- **Section 4 (Inequivalent Hadamard matrices in `NV₆₀`)**:
  - **Figure 2 (`B_{NV,2}`)**: `binaryHadamardBNV2`, `hNV2`, `hNV2OnNV`, verified Hadamard and embedded into `nvCode60` (`hNV2OnNV_row_cast_mem_nvCode60`, `generatedBy_hNV2OnNV_eq_nvCode60`).
  - **Proposition 7 (Section 4)**: `nvCode60_contains_two_inequivalent_hadamard` and `not_isHadamardEquiv_hNV2OnNV_nvHadamard29`, separated via the quadruple inner-product `4`-profile bound (`abs_quadrupleDot_nvHadamard29_le`, max `≤ 20` on `H_{NV^{(1)}(29)}` vs `28` on `H_{NV,2}`).
- **Section 5 (Four-negacirculant codes of length 60)**:
  - **Proposition 8 (Section 5)**: `exists_fourNegacirculant_equiv_each_length60` (`QR₆₀ ≅ codeC₁`, `P₆₀ ≅ codeC₂`, `NV₆₀ ≅ codeC₃` with full-rank `30 × 30` row-operation matrices and minimum distance `≥ 3`).
  - **Remark 10 (Section 5)**: explicit order-29 automorphisms (`aut29QR60`, `aut29P60`, `aut29NV60`) and `three_inequivalent_length60_order29_codes` proving `codeC₁, codeC₂, codeC₃` are pairwise inequivalent `[60, 30]` self-dual ternary codes admitting order-29 monomial automorphisms.

*Boundary note*: Cited external literature background mentioned in prose (such as the Mallows–Sloane extremal bound, exact minimum distance `18` / weight counts in Table 1, cited computer searches for `|Aut(H_{NV^{(1)}(29)})|`, the Remark 9 construction of `D_{60,1}, D_{60,2}`, and the uniqueness classification of order-29 length-60 extremal codes) is background context rather than a compiled theorem of this paper and is not asserted as axioms or standalone theorems here.

## Module Map

### `Papers/arxiv_2205_15498/`
- [`Papers/arxiv_2205_15498.lean`](Papers/arxiv_2205_15498/) — public umbrella re-exporting all seven paper modules.
- [`NebeVillarCode.lean`](Papers/arxiv_2205_15498/NebeVillarCode.lean) — quartic character entries, `X, Y, B_w, B_{εw}`, `nvGenMatrix`, `nvCode`, `nvHadamard`, and Eq. (4).
- [`HadamardCharacterization.lean`](Papers/arxiv_2205_15498/HadamardCharacterization.lean) — Szekeres SDS equivalence (Theorem 5), matrix identities (`X² + Y² = -pI`, `B_w B_{εw} + B_{εw} B_w = 0`), self-duality, `NV^{(1)}(p) ≅ NV^{(-1)}(p)`, Theorem 2, and Section 3 propositions (Propositions 3 and 6).
- [`NV60BinaryHadamardData.lean`](Papers/arxiv_2205_15498/NV60BinaryHadamardData.lean) — `B_{NV,2}` bitmask rows (Figure 2), `hNV2`, `isHadamard_hNV2`, and the quadruple inner-product witness (`28`).
- [`NV60BinaryHadamard.lean`](Papers/arxiv_2205_15498/NV60BinaryHadamard.lean) — isomorphism to `nvCode60`, `4`-profile upper bound (`≤ 20`) on `nvHadamard 29 1`, and Proposition 7 (`nvCode60_contains_two_inequivalent_hadamard`).
- [`FourNegacirculantWitnesses.lean`](Papers/arxiv_2205_15498/FourNegacirculantWitnesses.lean) — Section 5 generator rows `rAᵢ, rBᵢ`, `codeC₁..₃`, Gram identities, column checks, and row-operation equivalence witnesses.
- [`FourNegacirculantEquivalence.lean`](Papers/arxiv_2205_15498/FourNegacirculantEquivalence.lean) — self-duality, minimum distance `≥ 3`, Proposition 8 (`exists_fourNegacirculant_equiv_each_length60`), and order-29 automorphisms (Remark 10).
- [`Length60Order29Invariant.lean`](Papers/arxiv_2205_15498/Length60Order29Invariant.lean) — Sylow-29 conjugacy in `monomialAut` and `K₂₉` cyclotomic invariant separating `P₆₀`, `NV₆₀`, and `QR₆₀` (`nebe_villar_length60_proposition`, `three_inequivalent_length60_order29_codes`).

### Shared Library Modules Added in `PaperLib/`
- `PaperLib.Combinatorics.HadamardMatrix.QuadrupleProfile` — Hadamard quadruple dot-product (`4`-profile) invariance.
- `PaperLib.Combinatorics.HadamardMatrix.SupplementaryDifferenceSet` — SDS Hadamard construction (Lemma 4) and Szekeres quartic-coset SDSs.
- `PaperLib.InformationTheory.Coding.Negacirculant` — negacirculant matrices and self-dual four-negacirculant linear codes.
- `PaperLib.InformationTheory.Coding.TernarySelfDual` — ternary self-dual / extremal codes, `4 ∣ n`, `12 ∣ n` Hadamard divisibility, extremality of `TauCeti.tetracode`, `plessSymmetryCode`, and `extendedQRCode`.

## Source & Attribution

- **Title**: *Hadamard matrices related to a certain series of ternary self-dual codes*
- **Authors**: Makoto Araya, Masaaki Harada, and Koji Momihara
- **Source**: [https://arxiv.org/abs/2205.15498](https://arxiv.org/abs/2205.15498) (`arXiv:2205.15498v1`, DOI [10.1007/s10623-022-01127-y](https://doi.org/10.1007/s10623-022-01127-y))
- **Retained Copyright Notice**: Copyright © 2022 Makoto Araya, Masaaki Harada, and Koji Momihara
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties (CC BY 4.0 §5).
- **Adaptation Notice**: Adapted work (AI-generated Lean 4 formalization and documentation translated and formalized from the preprint). No endorsement by the original authors is implied.
