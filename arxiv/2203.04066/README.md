# Formalization of `arXiv:2203.04066v1`: *Chirality in Affine Spaces and in Spacetime*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records local statement discrepancies encountered while formalizing Michel Petitjean, *Chirality in Affine Spaces and in Spacetime* (`arXiv:2203.04066v1`, `main.tex`). Every counterexample and amended theorem below is formally verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Set Unions vs. Generated Subgroups in Theorem 10 and Theorem 11 (`main.tex:401, 427`)

- **Compiled source statements**:
  - `main.tex:401` (Theorem 10(a)): *"The isometry group $\mathcal{Q} = \mathcal{K} \cup \mathcal{R}$ is the direct product of $\mathcal{K}$ and $\mathcal{R}$, that is, $\mathcal{Q} = \mathcal{K} \times \mathcal{R}$."*
  - `main.tex:427` (Theorem 11(a)): *"The isometry group $\mathcal{L} = \mathcal{B} \cup \mathcal{Q}$ is an outer semidirect product of $\mathcal{B}$ and $\mathcal{Q}$, that is, $\mathcal{L} = \mathcal{B} \rtimes \mathcal{Q}$."*
- **Note**: Set unions of nontrivial subgroups are not closed under multiplication unless one subgroup contains the other.
  - Formally disproved for $\mathcal{K} \cup \mathcal{R}$ in `Papers.arxiv_2203_04066.not_mul_closed_galK_union_galR` (`timeRev` times `halfTurnAbout diagAxisVec diagAxisVec_ne_zero` lies outside `(galK : Set FullGalileanGroup) ∪ (galR : Set FullGalileanGroup)`).
  - Formally disproved for $\mathcal{B} \cup \mathcal{Q}$ in `Papers.arxiv_2203_04066.not_mul_closed_galB_union_galQ` (a nonzero boost times `timeRev` lies outside `(galB : Set FullGalileanGroup) ∪ (galQ : Set FullGalileanGroup)`).
- **Repair in formalization**: $\mathcal{Q}$ and $\mathcal{L}$ are formalized as the subgroup joins `galQ := galK ⊔ galR` and `galL := galB ⊔ galQ`, which satisfy `galQ ≃* galK × galR` (`Papers.arxiv_2203_04066.galQMulEquiv`) and `galL ≃* galB ⋊[galQActGalB] galQ` (`Papers.arxiv_2203_04066.galLMulEquiv`).

### 2. Boost Conjugation Sign and Velocity Factor in Theorem 11 Proof (`main.tex:442-443`)

- **Compiled source text** (`main.tex:442-443`):
  *"For all $b_v \in \mathcal{B}$ of direction $v \in \mathbb{R}^3$, and for all $q_\Omega \in \mathcal{Q}$ and for all vectors $(t,x)$, we observe that $(q_\Omega b_v q_\Omega^{-1})(t,x)=(t,x+t \Omega v))$. Then, $t$ being a real, we deduce that $q_\Omega b_v q_\Omega^{-1}$ is a boost of direction $t \Omega v$..."*
- **Note**: When $q_\Omega$ reverses time ($\varepsilon(q_\Omega) = -1$, e.g. $T$ or $PT$), $q_\Omega^{-1}(t, x) = (-t, \Omega^{-1} x)$, so $(q_\Omega b_v q_\Omega^{-1})(t, x) = (t, x - t \Omega v)$, giving boost velocity $\varepsilon(q_\Omega) \Omega v$ rather than $+\Omega v$ (and the velocity vector itself does not include the scalar time coordinate $t$).
  - Formally witnessed by `Papers.arxiv_2203_04066.timeRev_conj_boostOf` (`timeRev * boostOf v * timeRev⁻¹ = boostOf (-v)`) and `Papers.arxiv_2203_04066.timeRev_conj_boostOf_ne`.
- **Repair in formalization**: `Papers.arxiv_2203_04066.galQ_conj_boostOf` proves the exact conjugation identity $q b_v q^{-1} = b_{\varepsilon(q) \cdot \Omega(q) v}$, which nonetheless lies in `galB` (`Papers.arxiv_2203_04066.galB_normal_in_galL`), preserving Theorem 11(a)–(c).

### 3. Translation Conjugation Sign and Normal Subgroup Statement in Theorem 12 Proof (`main.tex:484-487`)

- **Compiled source text**:
  - `main.tex:484-485`: *"$(q_\Omega \tau q_\Omega^{-1})(t,x)=(t+s,x+\Omega z)$. We deduce that $q_\Omega \tau q_\Omega^{-1}$ is a translation of parameter $(s,\Omega z)$."*
  - `main.tex:487`: *"Finally, it appears that $\mathcal{L}$ is a normal subgroup of $GAL(1,3)$."*
- **Discrepancies**:
  1. When $\varepsilon(q_\Omega) = -1$, conjugating a spacetime translation $(s, z)$ by $q_\Omega$ negates the temporal offset $s$, giving $(t + \varepsilon(q_\Omega) s, x + \Omega z)$. Formally witnessed by `Papers.arxiv_2203_04066.timeRev_conj_transOf` (`timeRev * transOf s z * timeRev⁻¹ = transOf (-s) z`) and `Papers.arxiv_2203_04066.timeRev_conj_transOf_ne`.
  2. The subgroup shown to be normal in $GAL(1, 3) = \mathcal{T} \rtimes \mathcal{L}$ (by verifying $b_v \tau b_v^{-1} \in \mathcal{T}$ and $q_\Omega \tau q_\Omega^{-1} \in \mathcal{T}$) is $\mathcal{T}$ (`instGalTNormal`), whereas $\mathcal{L}$ is **not** normal in $GAL(1, 3)$: conjugating $P \in \mathcal{L}$ by a nonzero spatial translation $(0, z)$ yields $(t, x) \mapsto (t, -x + 2z) \notin \mathcal{L}$. Formally proved in `Papers.arxiv_2203_04066.not_normal_galL_in_fullGalileanGroup`.
- **Repair in formalization**: `Papers.arxiv_2203_04066.galQ_conj_transOf` and `Papers.arxiv_2203_04066.fullGalileanGroup_conj_transOf` prove the exact conjugation formulas, and `Papers.arxiv_2203_04066.instGalTNormal` proves normality of $\mathcal{T}$, establishing `fullGalileanGroupMulEquiv : FullGalileanGroup ≃* galT ⋊[galLActGalT] galL` (Theorem 12).

### 4. Rotating Cone Symmetry and Typographical Notes in Section 9 (`main.tex:508, 514`) and Theorem 8 (`main.tex:364`)

- **Compiled source text**:
  - `main.tex:508`: prints *"the linear velocity $\eta$ of the mass center $x_c$, and the angular momentum $\eta$ about $x_c$"*, while `main.tex:510` refers to the linear velocity as $\nu = 0$ and the angular momentum as $\eta$.
  - `main.tex:514`: *"Obviously, applying both isometries $P$ and $T$ together leaves the object $(\rho,\nu,\eta)$ invariant."*
  - `main.tex:364`: prints *"square of two rotations"* where the proof means the square of a rotation (`α = (α / 2) + (α / 2)`, proved in general in `Papers.arxiv_2203_04066.isDirect_galR`).
- **Discrepancy at `main.tex:514`**: Bare $PT$ sends $(t, x) \mapsto (-t, -x)$, which flips a homogeneous solid cone across the origin (swapping apex and base so the mass density $\rho$ is not invariant) and also reverses axial angular momentum $\eta \mapsto -\eta$ when $\omega \neq 0$.
  - Formally disproved in `Papers.arxiv_2203_04066.parityTimeInv_not_mem_symmetryGroup_rotatingCone`, `Papers.arxiv_2203_04066.parityTimeInv_not_mem_symmetryGroup_rotatingCone_apex`, and `Papers.arxiv_2203_04066.parityTimeInv_not_mem_symmetryGroup_rotatingCone_of_angularMomentum`.
- **Repair in formalization**: As indicated earlier in `main.tex:498, 511-513`, composing $PT$ with the spatial $\pi$-rotation $R_\pi \in SO(3)$ (`halfTurnAbout n hn`) about a normal $n \neq 0$ to a symmetry plane containing the cone axis $u$ ($\langle n, u \rangle = 0$, e.g. $n = (1, 1, 1)$) produces $R_\pi P T = \sigma_\Pi T$, which is indirect in $GAL(1, 3)$ and leaves $(\rho, \nu, \eta)$ invariant (`Papers.arxiv_2203_04066.halfTurn_mul_parityTime_mem_symmetryGroup`, `Papers.arxiv_2203_04066.rotatingCone_isAchiral`).

## Source & Attribution

- **Title**: *Chirality in Affine Spaces and in Spacetime*
- **Author(s)**: Michel Petitjean
- **Copyright**: Copyright © 2022 Michel Petitjean (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.04066 (`arXiv:2203.04066v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled sections, definitions, theorems, corollaries, and remarks of Michel Petitjean, *Chirality in Affine Spaces and in Spacetime* (`arXiv:2203.04066v1`, `main.tex`). Every declaration is proved with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture axioms.

All declarations live inside `namespace Papers.arxiv_2203_04066` and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`SemidirectProduct`, `IsKleinFour`, `AffineEquiv`, `AffineIsometryEquiv`, `EuclideanSpace ℝ (Fin n)`, `QuadraticForm.ofRealInner`, `QuadraticForm.realSignatureForm`, `TauCeti.QuadraticMap.orthogonalGroup`, `TauCeti.QuadraticMap.specialOrthogonalGroup`, `TauCeti.specialOrthogonalGroup`, `CliffordAlgebra.orthogonalSpinorNorm`, and `TauCeti.reflection_orthogonal_singleton_apply`). Local statement discrepancies in Sections 8–9 are amended in the main proofs and accompanied by formal counterexamples under standard Lean axioms in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Coverage |
|:--- |:--- |
| [`Papers/arxiv_2203_04066.lean`](Papers/arxiv_2203_04066/) | Top-level umbrella importing all six submodules |
| [`DirectIsometry.lean`](Papers/arxiv_2203_04066/DirectIsometry.lean) | Sections 2–4: direct/indirect dichotomy, symmetry & chirality, composition rules (R1)–(R4), semidirect & direct products (Definitions 1–4, Remark 1, Theorems 1–4) |
| [`QuadraticOrthogonal.lean`](Papers/arxiv_2203_04066/QuadraticOrthogonal.lean) | Section 5 (Theorem 5): reflection classification of $O(Q)$ via determinant and spinor norm, Cartan–Dieudonné decomposition, and directness of definite $SO(Q)$ |
| [`AffineAndMinkowski.lean`](Papers/arxiv_2203_04066/AffineAndMinkowski.lean) | Sections 5–6 (Theorems 6–7, Corollary 1, Section 6): affine orthogonal groups, Euclidean spaces via Mazur–Ulam, and Lorentz–Minkowski / Poincaré groups in signatures $(1, 3)$ and $(3, 1)$ |
| [`GalileanSpacetime.lean`](Papers/arxiv_2203_04066/GalileanSpacetime.lean) | Sections 7–8 (Theorems 8–12): Newton–Cartan spacetime, $Gal(1, 3)$, Klein four-group $\mathcal{K}$, repaired joins $\mathcal{Q} = \mathcal{K} \vee \mathcal{R}$ and $\mathcal{L} = \mathcal{B} \vee \mathcal{Q}$, $GAL(1, 3) \cong \mathcal{T} \rtimes \mathcal{L}$, and full classification |
| [`RotatingCone.lean`](Papers/arxiv_2203_04066/RotatingCone.lean) | Section 9: rotating homogeneous solid circular cone in Newton–Cartan spacetime, invariance under $R_\pi P T = \sigma_\Pi T$, achirality, and symmetry |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2203_04066/ErrataCounterexamples.lean) | Formal counterexamples under standard Lean axioms witnessing the statement discrepancies cataloged in [Formalization Notes](#formalization-notes) |

## Source Correspondence

| Source reference (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2203_04066` | Notes |
|:--- |:--- |:--- |
| Section 1 (`main.tex:72`) | Summary & references in module docstrings | Survey introduction; no new formal claims |
| Definitions 1–2, Remark 1 (`main.tex:99, 107, 137`) | `symmetryGroup`, `IsSymmetric` | Group-action space formulation requiring no metric axioms |
| Definition 3 (`main.tex:115`) | `directSubgroup`, `IsDirect`, `IsIndirect`, `isDirect_iff_exists_list_sq`, `instDirectSubgroupNormal` | Direct subgroup generated by squares |
| Definition 4 (`main.tex:125`) | `IsAchiral`, `IsChiral`, `isChiral_iff_not_isAchiral`, `isSymmetric_of_isAchiral` | Achirality and chirality on arbitrary group-action spaces |
| Theorem 1 (`main.tex:155`) | `rule_R1`, `rule_R2`, `rule_R3`, `rule_R4`, `exists_indirect_mul_indirect_direct`, `exists_indirect_mul_indirect_indirect` | Includes sharpness witnesses for both branches of (R4) |
| Theorem 2 (`main.tex:184`) | `semidirectProduct_isDirect_inr`, `semidirectProduct_isDirect_inl` | Outer semidirect product direct-element embeddings |
| Theorem 3 (`main.tex:219`) | `semidirectProduct_isIndirect_inr` | Outer semidirect product indirect-element embedding |
| Theorem 4 (`main.tex:233`) | `prod_isIndirect_inr`, `prod_isIndirect_inl`, `prod_isDirect_inr`, `prod_isDirect_inl` | Direct product factor embeddings |
| Theorem 5 (`main.tex:257`) | `isIndirect_list_prod_reflectionOrthogonal_of_odd`, `isDirect_list_prod_reflectionOrthogonal_of_even_of_even_neg`, `isIndirect_list_prod_reflectionOrthogonal_of_even_of_odd_neg`, `exists_reflectionListProd_eq`, `isDirect_orthogonalGroup_iff` | Complete determinant + spinor-norm classification of $O(Q)$ |
| Theorem 6 (`main.tex:283`) | `isDirect_multiplicative_of_module`, `isDirect_translationSubgroup`, `isDirect_translationToAffineOrthogonal`, `isDirect_galT` | Directness of affine and Galilean translations |
| Theorem 7 (`main.tex:295`) | `affineOrthogonalEquivSemidirect`, `clasonrt_semidirect_inr`, `clasonrt_semidirect_inl_mul_inr`, `clasonrt_semidirect_inr_mul_inl`, `clasonrt_affineOrthogonal_translation_comp`, `isDirect_affineOrthogonalGroup_iff` | Affine orthogonal classification over general $(p, q)$ |
| Corollary 1 (`main.tex:317`) | `isDirect_mul_of_isIndirect_of_posDef`, `cor_CLASONRTE_affineIsometryEquiv`, `cor_CLASONRTE_isometryEquiv`, `cor_CLASONRTE_euclideanSpace_affineIsometryEquiv`, `cor_CLASONRTE_euclideanSpace_isometryEquiv` | Euclidean specialization via `QuadraticForm.ofRealInner` and Mazur–Ulam |
| Section 6 (`main.tex:327`) | `LorentzGroup13`, `PoincareGroup13`, `LorentzGroup31`, `PoincareGroup31`, `lorentz13MulEquivLorentz31`, `poincare13MulEquivPoincare31`, `isDirect_spatialRotationEmbedding13`, `isDirect_lorentzBoost13`, `isIndirect_parity13`, `isIndirect_timeReversal13`, `isIndirect_parityTime13`, `isIndirect_parityTime31` | Signature equivalence, generators, and indirectness of $P$, $T$, $PT$ |
| Theorem 8 (`main.tex:359`) | `NewtonCartanSpacetime`, `temporalDist`, `spatialDist`, `FullGalileanGroup`, `HGal13`, `Gal13`, `isDirect_galR`, `isDirect_galB`, `isDirect_HGal13`, `isDirect_Gal13`, `isDirect_fullGalileanGroup_iff` | Inhomogeneous Galilean group directness and full $GAL(1, 3)$ classification |
| Theorem 9 (`main.tex:386`) | `galK`, `galKMulEquivZMod2Prod`, `instIsKleinFourGalK`, `isDirect_galK_iff`, `isIndirect_galK_of_ne_one` | Klein four-group structure and indirectness of $P$, $T$, $PT$ |
| Theorem 10 (`main.tex:400`) | `galQ`, `galK_comm_galR`, `galK_inf_galR`, `galQMulEquiv`, `isDirect_galQ_of_galR`, `isIndirect_galQ_of_galK` | Repaired subgroup join (`not_mul_closed_galK_union_galR` in [Formalization Notes](#formalization-notes)) |
| Theorem 11 (`main.tex:426`) | `galL`, `galQ_conj_boostOf`, `galB_normal_in_galL`, `galLMulEquiv`, `isDirect_galL_of_galQ`, `isIndirect_galL_of_galQ` | Repaired subgroup join & conjugation sign ([Formalization Notes](#formalization-notes)) |
| Theorem 12 (`main.tex:450`) | `boostOf_conj_transOf`, `galQ_conj_transOf`, `instGalTNormal`, `fullGalileanGroupMulEquiv`, `isDirect_fullGalileanGroup_of_galL`, `isIndirect_fullGalileanGroup_of_galL` | Repaired $\varepsilon$ sign & normality of $\mathcal{T}$ (`not_normal_galL_in_fullGalileanGroup` in [Formalization Notes](#formalization-notes)) |
| Section 9 (`main.tex:494`) | `coneDomain`, `coneDensity`, `ConeProbe`, `rotatingConeObject`, `halfTurnAbout`, `halfTurn_mul_parityTime_mem_symmetryGroup`, `isIndirect_halfTurn_mul_parityTime`, `rotatingCone_isAchiral`, `rotatingCone_isAchiral_sample`, `rotatingCone_isSymmetric` | Repaired symmetry $R_\pi P T = \sigma_\Pi T$ (`parityTimeInv_not_mem_symmetryGroup_rotatingCone` in [Formalization Notes](#formalization-notes)) |
| Section 10 (`main.tex:521`) | Concluding discussion | Prose summary of geometric chirality principles; no additional formal claims |
