# Formalization of `arXiv:2208.02158v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Nobutaka Boumuki, *An example of a domain in a complex flag manifold* (`arXiv:2208.02158v1`), constructing an open flag domain $D = Sp(1, 1) \cdot o$ in the compact complex flag manifold $X = Sp(2, \mathbb{C}) / B$ containing a compact connected $1$-dimensional complex submanifold $Z = S \cdot o$ inside a fiber of the natural holomorphic projection $\Pr : Sp(2, \mathbb{C}) / B \to Sp(2, \mathbb{C}) / Q$, while admitting only constant holomorphic functions ($\mathcal{O}(D) \cong \mathbb{C}$).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *An example of a domain in a complex flag manifold*
- **Author(s)**: Nobutaka Boumuki
- **Copyright**: Copyright © 2022 Nobutaka Boumuki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.02158 (`arXiv:2208.02158v1`); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized claims**:
  - **Section 1**: simply connected complex semisimple Lie group $G_{\mathbb{C}} = Sp(2, \mathbb{C})$, closed connected solvable Borel subgroup $B$, compact connected complex flag manifold $X = G_{\mathbb{C}} / B$, proper closed connected complex parabolic subgroup $Q \subsetneq G_{\mathbb{C}}$, compact connected $1$-dimensional complex analytic submanifold $Z \subset X$, open connected domain $D \subset X$, equivariant holomorphic submersion $\Pr : G_{\mathbb{C}} / B \to G_{\mathbb{C}} / Q$, and all four conditions `(c1)` $B \subset Q$, `(c2)` $Z$ contained in a fiber of $\Pr$, `(c3)` $Z \subset D$, and `(c4)` $\mathcal{O}(D) \cong \mathbb{C}$ (`section_one_counterexample`).
  - **Example 1**: explicit Lie subalgebras $\mathfrak{b}, \mathfrak{q} \subset \mathfrak{sp}(2, \mathbb{C})$, root-space decomposition $\mathfrak{b} = \mathfrak{h} \oplus \bigoplus_{\alpha < 0} \mathfrak{g}^\alpha$, Cartan subalgebra $\mathfrak{h}$, compact connected subgroup $S \subset G = Sp(1, 1)$ with $S \cong U(1) \times Sp(1)$, claims `(i)`–`(v)` (including explicit $U(1) \times U(1)$ stabilizer identifications and real dimensions $\dim_{\mathbb{R}} Z = 2$, $\dim_{\mathbb{R}} D = 8 = \dim_{\mathbb{R}}(G_{\mathbb{C}} / B)$), and `(c1)`–`(c4)` (`example_one_results`).
- **Context outside formal claims**: Bibliographic discussion in Section 1 noting that `(c2)` and `(c4)` distinguish conditions (1) and (16) in Kollár's Theorem 2 (`[K]`, citing `[B2, HHL, Hu, T]`) is motivating commentary rather than a theorem proved inside the paper.

## Module Map

- `Papers/arxiv-2208.02158.lean`: umbrella export of the formalization.
- `Papers/arxiv-2208.02158/Algebra.lean`: `Sp2C = Matrix.symplecticGroup (Fin 2) ℂ`, `sp2C = LieAlgebra.Symplectic.sp (Fin 2) ℂ`, `bAlg ≤ qAlg`, `isSemisimple_sp2`, normalizers `B ≤ Q < ⊤`, closedness, and flag-invariance characterizations.
- `Papers/arxiv-2208.02158/RealForm.lean`: signature matrix `K11`, real form `G = Sp(1, 1)`, real Lie algebra `gReal`, compact subgroup `S ≃ₜ* U(1) × Sp(1)`, `(i)` `S ⊓ B = G ⊓ B ≃ₜ* U(1) × U(1)`, `(iv)` `S * B ⊆ Q`, `Sp2`, `K = G ⊓ Sp2 ≃ₜ* SU(2) × SU(2)`, `KC`, and `kAlg ⊔ bAlg = ⊤`.
- `Papers/arxiv-2208.02158/Decomposition.lean`: Cartan/negative-root decomposition of `bAlg`, global topological coordinates for `B` and `Q` (connectedness), Iwasawa decomposition `Sp(2, ℂ) = Sp(2) · B`, compactness of `Sp2C ⧸ B` and `Sp2C ⧸ Q`, `K_ℂ = K · (K_ℂ ∩ B)`, and Bruhat big-cell coordinates.
- `Papers/arxiv-2208.02158/SimplyConnected.lean`: polar deformation retractions `Sp2C ≃ₕ Sp2` and `G ≃ₕ K`, quaternionic unitary identification `Sp2 ≃ₜ* U(2, ℍ)`, Van Kampen proof of `SimplyConnectedSpace Sp2C`, and `PathConnectedSpace ↥G`.
- `Papers/arxiv-2208.02158/LieGroups.lean`: Cayley-atlas complex and real Lie group structures on `Sp2C`, `Q`, `B`, and `G`.
- `Papers/arxiv-2208.02158/FlagManifolds.lean`: complex analytic manifold structures on `Sp2C ⧸ B` ($\mathbb{C}^4$) and `Sp2C ⧸ Q ≃ₘ ℂℙ³` ($\mathbb{C}^3$), holomorphic left actions, and the holomorphic submersion `Pr : Sp2C ⧸ B → Sp2C ⧸ Q`.
- `Papers/arxiv-2208.02158/SubmanifoldsAndOrbits.lean`: orbits `Z = S · o` and `D = G · o`, `(c3)` `Z ⊆ D`, `(v)` `Z ⊆ Q / B = Pr⁻¹(o)`, `(c2)`, homogeneous homeomorphisms `(ii)` and `(iii)`, domain openness of `D`, and `TauCeti.IsMAnalyticSubmanifold` dimension proofs (`dim_ℂ Z = 1`, `dim_ℝ Z = 2`, `dim_ℝ D = 8 = dim_ℝ X`).
- `Papers/arxiv-2208.02158/HolomorphicRigidity.lean`: Cauchy–Riemann Lie-derivative vanishing along `gReal` and `kAlg ⊔ bAlg = ⊤` rigidity yielding `(c4)` `O(D) ≃ₐ[ℂ] ℂ` for both `MDifferentiableOn` functions and `TauCeti.holomorphicStructureSheaf`.
- `Papers/arxiv-2208.02158/Main.lean`: `isCartanSubalgebra_cartanH`, `isSolvable_bAlg`, `B_lt_top`, explicit `U(1) × U(1)` denominator identifications for `(ii)` and `(iii)`, and bundled main theorems `section_one_counterexample` and `example_one_results`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2208_02158'
lake exe axioms --module 'Papers.arxiv_2208_02158'
```
