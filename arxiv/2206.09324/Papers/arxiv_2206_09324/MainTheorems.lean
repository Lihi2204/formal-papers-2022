module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyeok Kye, "Choi matrices revisited",
   arXiv:2206.09324 (v1), https://arxiv.org/abs/2206.09324, DOI:
   https://doi.org/10.1063/5.0107646. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09324.OrderIso
public import Papers.arxiv_2206_09324.SchmidtRank

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Characterizations of Generalized and Paulsen–Shultz Choi Matrices

Main equivalence theorems and Paulsen–Shultz basis duality and ket-bra characterizations for
`arXiv:2206.09324v1` (*Choi matrices revisited*, S.-H. Kye):
1. Eight-way equivalence characterizing when $S = C_\sigma \in M_n(M_n(\mathbb{C}))$ satisfies the
   Choi correspondence ($n \ge 1$), linking complete-positivity preservation under precomposition,
   cone-image preservation under postcomposition, complete order isomorphisms, conjugation maps
   $\mathrm{Ad}_s$ for nonsingular $s \in M_n(\mathbb{C})$, positive rank-one full-Schmidt-rank
   bipartite operators, and universal or existential bipartite basis ket-bra decompositions,
   together with empty-index boundary sharpness for the rank-one condition.
2. Identification of the Paulsen–Shultz transposed operator $C_{\mathcal{B}}^T$ with the
   `matrixPairing` transpose-dual $C_{\mathcal{B}}^*$, unconditional four-way characterizations for
   arbitrary families and $\mathbb{C}$-bases $\mathcal{B}$ of $M_n(\mathbb{C})$, exact equivalence
   between pointwise ket-bra bases $b_{ij} = |\zeta_i\rangle\langle\zeta_j|$ and complete order
   isomorphisms $C_{\mathcal{B}}$, and the repaired four-way basis equivalence under complete
   positivity of $C_{\mathcal{B}}$.

## Main declarations

- `Papers.arxiv_2206_09324.choi_correspondence_tfae`,
  `Papers.arxiv_2206_09324.choiMatrix_correspondence_tfae`,
  `Papers.arxiv_2206_09324.choi_correspondence_unconditional_tfae`,
  `Papers.arxiv_2206_09324.satisfiesChoiCorrespondence_iff_exists_isUnit_choiMatrix_adMap`,
  `Papers.arxiv_2206_09324.choi_correspondence_rank_ne_one_of_isEmpty`: eight-way Choi
  correspondence equivalence, unconditional seven-way and $\mathrm{Ad}_s$ characterizations, and
  empty-index boundary sharpness for the $n \ge 1$ dimension convention.
- `Papers.arxiv_2206_09324.paulsenShultzCT_eq_transposeDual`,
  `Papers.arxiv_2206_09324.paulsenShultz_family_tfae`,
  `Papers.arxiv_2206_09324.paulsenShultz_basis_tfae`,
  `Papers.arxiv_2206_09324.exists_basis_ketBra_iff_isCompleteOrderIso_paulsenShultzC`,
  `Papers.arxiv_2206_09324.paulsenShultz_choi_correspondence_of_exists_basis_ketBra`,
  `Papers.arxiv_2206_09324.paulsenShultz_basis_ketBra_tfae_of_isCompletelyPositive`:
  Paulsen–Shultz duality, unconditional family and basis equivalences, ket-bra characterization of
  complete order isomorphisms, and repaired four-way basis equivalence.

## Source correspondence

Cites `main.tex` (`arXiv:2206.09324v1`):
- Eq. (7), Eq. (8), Eq. (9) and Theorem 1 (lines 236–290): `choi_correspondence_tfae`,
  `choiMatrix_correspondence_tfae`, `choi_correspondence_unconditional_tfae`,
  `satisfiesChoiCorrespondence_iff_exists_isUnit_choiMatrix_adMap`,
  `choi_correspondence_rank_ne_one_of_isEmpty`.
- Eq. (2), Eq. (3) and Theorem 2 (lines 297–342): `paulsenShultzCT_eq_transposeDual`,
  `paulsenShultz_family_tfae`, `paulsenShultz_basis_tfae`,
  `exists_basis_ketBra_iff_isCompleteOrderIso_paulsenShultzC`,
  `paulsenShultz_choi_correspondence_of_exists_basis_ketBra`,
  `paulsenShultz_basis_ketBra_tfae_of_isCompletelyPositive`.

## Formalization notes

In the Paulsen–Shultz basis characterization (`arXiv:2206.09324v1`, Theorem 2, lines 322–342),
conditions `(i)`, `(ii)`, `(iii)` and the bipartite tensor-sum identity $\sum_{i,j} b_{ij} \otimes
b_{ij} = \sum_{i,j} |\xi_i\rangle\langle\xi_j| \otimes |\eta_i\rangle\langle\eta_j|$ (line 323)
are unconditionally equivalent (`paulsenShultz_basis_tfae`), because $M_{\mathcal{B}} =
C_{\mathcal{B}} C_{\mathcal{B}}^T$ is invariant under complex orthogonal right-multiplications
$[C_{\mathcal{B}}] \mapsto [C_{\mathcal{B}}] O$ ($O O^{\mathsf{T}} = I_{n^2}$). However, the
pointwise ket-bra condition `(iv)` ($b_{ij} = |\zeta_i\rangle\langle\zeta_j|$ for a basis $\zeta$
of $\mathbb{C}^n$, lines 324–325 and 339–340) is strictly stronger: it holds iff
$C_{\mathcal{B}}$ is a complete order isomorphism
(`exists_basis_ketBra_iff_isCompleteOrderIso_paulsenShultzC`). Adding
`IsCompletelyPositive (paulsenShultzC B)` restores the full four-way equivalence
(`paulsenShultz_basis_ketBra_tfae_of_isCompletelyPositive`); counterexamples and non-redundancy
witnesses are proved in `Papers/arxiv_2206_09324/Witnesses.lean`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix
open CStarMatrix

namespace Papers.arxiv_2206_09324

/-! ### 1. Eight-way characterization of the Choi correspondence -/

section ChoiCorrespondenceTFAE

/-- Eight-way equivalence characterizing when $S = C_\sigma \in M_n(M_n(\mathbb{C}))$ on a nonempty
finite index type $n$ satisfies the Choi correspondence:
1. $S$ satisfies the Choi correspondence;
2. for every $m \ge 1$ and $\varphi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$, $\varphi$ is completely
   positive iff $\varphi \circ \sigma$ is completely positive;
3. for every $m \ge 1$, $\mathbb{CP}[M_m, M_n] = \{\sigma\} \circ \mathbb{CP}[M_m, M_n]$;
4. $\sigma$ is a complete order isomorphism;
5. $\sigma = \mathrm{Ad}_s$ for some invertible matrix $s \in M_n(\mathbb{C})^\times$;
6. $S \ge 0$, the flattened matrix of $S$ has rank $1$, and every nonzero vector in the range of
   `bipartiteEnd S` has full Schmidt rank $|n|$;
7. for every $\mathbb{C}$-basis $\xi$ of $\mathbb{C}^n$, there exists a $\mathbb{C}$-basis $\eta$
   of $\mathbb{C}^n$ with $S = \sum_{i,j} |\xi_i\rangle\langle\xi_j| \otimes
   |\eta_i\rangle\langle\eta_j|$;
8. there exist $\mathbb{C}$-bases $\xi, \eta$ of $\mathbb{C}^n$ with
   $S = \sum_{i,j} |\xi_i\rangle\langle\xi_j| \otimes |\eta_i\rangle\langle\eta_j|$. -/
theorem choi_correspondence_tfae {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (S : CStarMatrix n n (CStarMatrix n n ℂ))
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) (hS : S = choiMatrix σ) :
    List.TFAE
      [ SatisfiesChoiCorrespondence S,
        ∀ (m : ℕ) [NeZero m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
          IsCompletelyPositive φ ↔ IsCompletelyPositive (φ.comp σ),
        ∀ (m : ℕ) [NeZero m],
          {ψ : CStarMatrix (Fin m) (Fin m) ℂ →ₗ[ℂ] CStarMatrix n n ℂ | IsCompletelyPositive ψ} =
            (fun ψ ↦ σ.comp ψ) '' {ψ | IsCompletelyPositive ψ},
        IsCompleteOrderIso σ,
        ∃ s : CStarMatrix n n ℂ, IsUnit s ∧ σ = adMap s,
        0 ≤ S ∧ (ofMatrix.symm (blockNonUnitalStarAlgEquiv S)).rank = 1 ∧
          ∀ Ψ ∈ LinearMap.range (bipartiteEnd S), Ψ ≠ 0 →
            TensorProduct.tmulRank ℂ (n → ℂ) (n → ℂ) Ψ = Fintype.card n,
        ∀ ξ : Module.Basis n ℂ (n → ℂ), ∃ η : Module.Basis n ℂ (n → ℂ),
          S = ∑ i : n, ∑ j : n, tensorProd (ketBra (ξ i) (ξ j)) (ketBra (η i) (η j)),
        ∃ (ξ η : Module.Basis n ℂ (n → ℂ)),
          S = ∑ i : n, ∑ j : n, tensorProd (ketBra (ξ i) (ξ j)) (ketBra (η i) (η j)) ] := by
  have hsch := choiMatrix_adMap_schmidt_tfae S
  have h5_bridge : (∃ s : CStarMatrix n n ℂ, IsUnit s ∧ σ = adMap s) ↔
      ∃ s : CStarMatrix n n ℂ, IsUnit s ∧ S = choiMatrix (adMap s) := by
    rw [hS]
    refine exists_congr fun s ↦ and_congr_right fun _ ↦ ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
    exact choiEquiv.injective (by simpa only [choiEquiv_apply] using h)
  tfae_have 1 ↔ 2 := hS ▸ satisfiesChoiCorrespondence_choiMatrix_iff σ
  tfae_have 2 ↔ 4 := forall_isCompletelyPositive_iff_comp_iff_isCompleteOrderIso σ
  tfae_have 3 ↔ 4 := forall_cpCone_eq_image_comp_iff_isCompleteOrderIso σ
  tfae_have 4 ↔ 5 := isCompleteOrderIso_iff_exists_isUnit_adMap σ
  tfae_have 5 ↔ 6 := h5_bridge.trans (hsch.out 1 2)
  tfae_have 6 ↔ 7 := hsch.out 2 3
  tfae_have 7 ↔ 8 := hsch.out 3 4
  tfae_finish

/-- Eight-way equivalence characterizing when the Choi matrix $C_\sigma$ of a linear map
$\sigma : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ on a nonempty finite index type $n$ satisfies the
Choi correspondence. -/
theorem choiMatrix_correspondence_tfae {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    List.TFAE
      [ SatisfiesChoiCorrespondence (choiMatrix σ),
        ∀ (m : ℕ) [NeZero m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
          IsCompletelyPositive φ ↔ IsCompletelyPositive (φ.comp σ),
        ∀ (m : ℕ) [NeZero m],
          {ψ : CStarMatrix (Fin m) (Fin m) ℂ →ₗ[ℂ] CStarMatrix n n ℂ | IsCompletelyPositive ψ} =
            (fun ψ ↦ σ.comp ψ) '' {ψ | IsCompletelyPositive ψ},
        IsCompleteOrderIso σ,
        ∃ s : CStarMatrix n n ℂ, IsUnit s ∧ σ = adMap s,
        0 ≤ choiMatrix σ ∧
          (ofMatrix.symm (blockNonUnitalStarAlgEquiv (choiMatrix σ))).rank = 1 ∧
          ∀ Ψ ∈ LinearMap.range (bipartiteEnd (choiMatrix σ)), Ψ ≠ 0 →
            TensorProduct.tmulRank ℂ (n → ℂ) (n → ℂ) Ψ = Fintype.card n,
        ∀ ξ : Module.Basis n ℂ (n → ℂ), ∃ η : Module.Basis n ℂ (n → ℂ),
          choiMatrix σ = ∑ i : n, ∑ j : n, tensorProd (ketBra (ξ i) (ξ j)) (ketBra (η i) (η j)),
        ∃ (ξ η : Module.Basis n ℂ (n → ℂ)),
          choiMatrix σ =
            ∑ i : n, ∑ j : n, tensorProd (ketBra (ξ i) (ξ j)) (ketBra (η i) (η j)) ] :=
  choi_correspondence_tfae (choiMatrix σ) σ rfl

/-- Unconditional seven-way equivalence for any finite index type $n$ (without `[Nonempty n]`):
clauses `(i)`–`(v)`, `(vii)`, and `(viii)` of Theorem 1 hold for every `[Fintype n]`. -/
theorem choi_correspondence_unconditional_tfae {n : Type*} [Fintype n] [DecidableEq n]
    (S : CStarMatrix n n (CStarMatrix n n ℂ))
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) (hS : S = choiMatrix σ) :
    List.TFAE
      [ SatisfiesChoiCorrespondence S,
        ∀ (m : ℕ) [NeZero m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
          IsCompletelyPositive φ ↔ IsCompletelyPositive (φ.comp σ),
        ∀ (m : ℕ) [NeZero m],
          {ψ : CStarMatrix (Fin m) (Fin m) ℂ →ₗ[ℂ] CStarMatrix n n ℂ | IsCompletelyPositive ψ} =
            (fun ψ ↦ σ.comp ψ) '' {ψ | IsCompletelyPositive ψ},
        IsCompleteOrderIso σ,
        ∃ s : CStarMatrix n n ℂ, IsUnit s ∧ σ = adMap s,
        ∀ ξ : Module.Basis n ℂ (n → ℂ), ∃ η : Module.Basis n ℂ (n → ℂ),
          S = ∑ i : n, ∑ j : n, tensorProd (ketBra (ξ i) (ξ j)) (ketBra (η i) (η j)),
        ∃ (ξ η : Module.Basis n ℂ (n → ℂ)),
          S = ∑ i : n, ∑ j : n, tensorProd (ketBra (ξ i) (ξ j)) (ketBra (η i) (η j)) ] := by
  have h5_bridge : (∃ s : CStarMatrix n n ℂ, IsUnit s ∧ σ = adMap s) ↔
      ∃ s : CStarMatrix n n ℂ, IsUnit s ∧ S = choiMatrix (adMap s) := by
    rw [hS]
    refine exists_congr fun s ↦ and_congr_right fun _ ↦ ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
    exact choiEquiv.injective (by simpa only [choiEquiv_apply] using h)
  tfae_have 1 ↔ 2 := hS ▸ satisfiesChoiCorrespondence_choiMatrix_iff σ
  tfae_have 2 ↔ 4 := forall_isCompletelyPositive_iff_comp_iff_isCompleteOrderIso σ
  tfae_have 3 ↔ 4 := forall_cpCone_eq_image_comp_iff_isCompleteOrderIso σ
  tfae_have 4 ↔ 5 := isCompleteOrderIso_iff_exists_isUnit_adMap σ
  tfae_have 5 → 6 := by
    intro h5 ξ
    rcases isEmpty_or_nonempty n with h_empty | h_nonempty
    · exact ⟨ξ, by ext i; exact IsEmpty.elim h_empty i⟩
    · have h7 : ∀ ξ' : Module.Basis n ℂ (n → ℂ), ∃ η : Module.Basis n ℂ (n → ℂ),
          S = ∑ i : n, ∑ j : n,
            tensorProd (ketBra (ξ' i) (ξ' j)) (ketBra (η i) (η j)) :=
        ((choi_correspondence_tfae S σ hS).out 5 7).mp h5
      exact h7 ξ
  tfae_have 6 → 7 := fun h6 ↦ ⟨Pi.basisFun ℂ n, h6 (Pi.basisFun ℂ n)⟩
  tfae_have 7 → 5 :=
    fun h7 ↦ h5_bridge.mpr ((exists_isUnit_choiMatrix_adMap_iff_exists_basis_ketBra S).mpr h7)
  tfae_finish

/-- Unconditional characterization of the Choi correspondence on any finite index type $n$:
$S \in M_n(M_n(\mathbb{C}))$ satisfies the Choi correspondence if and only if
$S = C_{\mathrm{Ad}_s}$ for some invertible matrix $s \in M_n(\mathbb{C})^\times$. -/
theorem satisfiesChoiCorrespondence_iff_exists_isUnit_choiMatrix_adMap
    {n : Type*} [Fintype n] [DecidableEq n]
    (S : CStarMatrix n n (CStarMatrix n n ℂ)) :
    SatisfiesChoiCorrespondence S ↔
      ∃ s : CStarMatrix n n ℂ, IsUnit s ∧ S = choiMatrix (adMap s) := by
  let σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ := choiEquiv.symm S
  have hchoi : choiMatrix σ = S := by
    simpa only [choiEquiv_apply] using choiEquiv.apply_symm_apply S
  rw [← hchoi, satisfiesChoiCorrespondence_choiMatrix_iff_exists_isUnit_adMap]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  exact choiEquiv.injective (by simpa only [choiEquiv_apply] using h)

/-- Boundary sharpness of `[Nonempty n]` for the rank-one condition in `choi_correspondence_tfae`:
when $n$ is empty, every Choi matrix $C_\sigma$ satisfies the Choi correspondence while its
flattened matrix has rank $0 \ne 1$. -/
theorem choi_correspondence_rank_ne_one_of_isEmpty
    {n : Type*} [Fintype n] [DecidableEq n] [IsEmpty n]
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    SatisfiesChoiCorrespondence (choiMatrix σ) ∧
      (ofMatrix.symm (blockNonUnitalStarAlgEquiv (choiMatrix σ))).rank ≠ 1 := by
  refine ⟨(satisfiesChoiCorrespondence_choiMatrix_iff_exists_isUnit_adMap σ).mpr
    ⟨1, isUnit_one, ?_⟩, ?_⟩
  · ext x i
    exact (IsEmpty.false i).elim
  · have hzero : ofMatrix.symm (blockNonUnitalStarAlgEquiv (choiMatrix σ)) = 0 := by
      ext ⟨i, _⟩
      exact (IsEmpty.false i).elim
    rw [hzero, Matrix.rank_zero]
    exact zero_ne_one

end ChoiCorrespondenceTFAE

/-! ### 2. Paulsen–Shultz duality, basis equivalences, and ket-bra characterization -/

section PaulsenShultzCharacterizations

/-- For every $(n \times n)$-indexed family $\mathcal{B}$ in $M_n(\mathbb{C})$, the Paulsen–Shultz
transposed map $C_{\mathcal{B}}^T$ coincides with the `matrixPairing` transpose-dual map
$C_{\mathcal{B}}^*$. -/
theorem paulsenShultzCT_eq_transposeDual {n : Type*} [Fintype n] [DecidableEq n]
    (B : (n × n) → CStarMatrix n n ℂ) :
    paulsenShultzCT B = transposeDual (paulsenShultzC B) := by
  refine (stdUnitsBasis n).ext fun ⟨i, j⟩ ↦ ?_
  ext a b
  rw [stdUnitsBasis_apply, paulsenShultzCT_stdBasis, transposeDual_apply_entry,
    paulsenShultzC_stdBasis, matrixPairing_stdBasis_left]
  simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, stdBasis_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single (a, b) fun q hq ↦ ?_]
  · simp
  · have hne : ¬(q.1 = a ∧ q.2 = b) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
    simp [hne]

/-- Four-way equivalence for an arbitrary $(n \times n)$-indexed family $\mathcal{B}$ in
$M_n(\mathbb{C})$:
1. for every $m \ge 1$ and $\varphi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$, $\varphi$ is completely
   positive iff $0 \le C^{\mathcal{B}}_\varphi$;
2. the seed matrix $\Sigma_{\mathcal{B}} = \sum_{p} B_p \otimes B_p$ satisfies the Choi
   correspondence;
3. $M_{\mathcal{B}} = \mathrm{Ad}_s$ for some invertible matrix $s \in M_n(\mathbb{C})^\times$;
4. $\sum_{i,j} B_{(i,j)} \otimes B_{(i,j)} = \sum_{i,j} |\xi_i\rangle\langle\xi_j| \otimes
   |\eta_i\rangle\langle\eta_j|$ for some $\mathbb{C}$-bases $\xi, \eta$ of $\mathbb{C}^n$. -/
theorem paulsenShultz_family_tfae {n : Type*} [Fintype n] [DecidableEq n]
    (B : (n × n) → CStarMatrix n n ℂ) :
    List.TFAE
      [ ∀ (m : ℕ) [NeZero m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
          IsCompletelyPositive φ ↔ 0 ≤ basisChoi B φ,
        SatisfiesChoiCorrespondence (basisSigma B),
        ∃ s : CStarMatrix n n ℂ, IsUnit s ∧ paulsenShultzM B = adMap s,
        ∃ (ξ η : Module.Basis n ℂ (n → ℂ)),
          ∑ i : n, ∑ j : n, tensorProd (B (i, j)) (B (i, j)) =
            ∑ i : n, ∑ j : n, tensorProd (ketBra (ξ i) (ξ j)) (ketBra (η i) (η j)) ] := by
  tfae_have 1 ↔ 2 := by simp_rw [satisfiesChoiCorrespondence_iff, basisChoi_eq_genChoi]
  tfae_have 2 ↔ 3 := by
    rw [← choiMatrix_paulsenShultzM, satisfiesChoiCorrespondence_choiMatrix_iff_exists_isUnit_adMap]
  tfae_have 2 ↔ 4 := by
    rw [satisfiesChoiCorrespondence_iff_exists_isUnit_choiMatrix_adMap,
      exists_isUnit_choiMatrix_adMap_iff_exists_basis_ketBra, basisSigma_def, Fintype.sum_prod_type]
  tfae_finish

/-- Unconditional four-way equivalence for a $\mathbb{C}$-basis $\mathcal{B}$ of $M_n(\mathbb{C})$:
1. for every $m \ge 1$ and $\varphi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$, $\varphi$ is completely
   positive iff $0 \le C^{\mathcal{B}}_\varphi$;
2. $M_{\mathcal{B}} = \mathrm{Ad}_s$ for some invertible matrix $s \in M_n(\mathbb{C})^\times$;
3. $M_{\mathcal{B}} = \mathrm{Ad}_s$ for some matrix $s \in M_n(\mathbb{C})$;
4. $\sum_{i,j} B_{(i,j)} \otimes B_{(i,j)} = \sum_{i,j} |\xi_i\rangle\langle\xi_j| \otimes
   |\eta_i\rangle\langle\eta_j|$ for some $\mathbb{C}$-bases $\xi, \eta$ of $\mathbb{C}^n$. -/
theorem paulsenShultz_basis_tfae {n : Type*} [Fintype n] [DecidableEq n]
    (B : Module.Basis (n × n) ℂ (CStarMatrix n n ℂ)) :
    List.TFAE
      [ ∀ (m : ℕ) [NeZero m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
          IsCompletelyPositive φ ↔ 0 ≤ basisChoi B φ,
        ∃ s : CStarMatrix n n ℂ, IsUnit s ∧ paulsenShultzM B = adMap s,
        ∃ s : CStarMatrix n n ℂ, paulsenShultzM B = adMap s,
        ∃ (ξ η : Module.Basis n ℂ (n → ℂ)),
          ∑ i : n, ∑ j : n, tensorProd (B (i, j)) (B (i, j)) =
            ∑ i : n, ∑ j : n, tensorProd (ketBra (ξ i) (ξ j)) (ketBra (η i) (η j)) ] := by
  have hfam := paulsenShultz_family_tfae B
  tfae_have 1 ↔ 2 := hfam.out 1 3
  tfae_have 2 → 3 := fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩
  tfae_have 3 → 2 := by
    rintro ⟨s, hs⟩
    have hbij : Function.Bijective (adMap s) := hs ▸ bijective_paulsenShultzM B
    exact ⟨s, (bijective_adMap_iff_isUnit s).mp hbij, hs⟩
  tfae_have 2 ↔ 4 := hfam.out 3 4
  tfae_finish

/-- An $(n \times n)$-indexed family $\mathcal{B}$ in $M_n(\mathbb{C})$ has the pointwise ket-bra
form $B_{(i, j)} = |\zeta_i\rangle\langle\zeta_j|$ for some $\mathbb{C}$-basis $\zeta$ of
$\mathbb{C}^n$ if and only if the Paulsen–Shultz basis-change operator $C_{\mathcal{B}}$ is a
complete order isomorphism. -/
theorem exists_basis_ketBra_iff_isCompleteOrderIso_paulsenShultzC
    {n : Type*} [Fintype n] (B : (n × n) → CStarMatrix n n ℂ) :
    (∃ ζ : Module.Basis n ℂ (n → ℂ), ∀ i j : n, B (i, j) = ketBra (ζ i) (ζ j)) ↔
      IsCompleteOrderIso (paulsenShultzC B) := by
  classical
  rw [isCompleteOrderIso_iff_exists_isUnit_adMap]
  constructor
  · rintro ⟨ζ, hB⟩
    let e : (n → ℂ) ≃ₗ[ℂ] (n → ℂ) := (Pi.basisFun ℂ n).equiv ζ (Equiv.refl n)
    let M₁ : Matrix n n ℂ := LinearMap.toMatrix' e.toLinearMap
    let M₂ : Matrix n n ℂ := LinearMap.toMatrix' e.symm.toLinearMap
    have hM₁₂ : M₁ * M₂ = 1 := by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
    have hM₂₁ : M₂ * M₁ = 1 := by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
    let s : CStarMatrix n n ℂ := ofMatrix M₁.conjTranspose
    let s_inv : CStarMatrix n n ℂ := ofMatrix M₂.conjTranspose
    have hs_mul : s * s_inv = 1 := by
      apply ofMatrixRingEquiv.symm.injective
      change M₁.conjTranspose * M₂.conjTranspose = 1
      rw [← Matrix.conjTranspose_mul, hM₂₁, Matrix.conjTranspose_one]
    have hsinv_mul : s_inv * s = 1 := by
      apply ofMatrixRingEquiv.symm.injective
      change M₂.conjTranspose * M₁.conjTranspose = 1
      rw [← Matrix.conjTranspose_mul, hM₁₂, Matrix.conjTranspose_one]
    have hs_unit : IsUnit s := ⟨⟨s, s_inv, hs_mul, hsinv_mul⟩, rfl⟩
    have hvec (i : n) : (ofMatrix.symm s).conjTranspose *ᵥ Pi.single i 1 = ζ i := by
      change M₁.conjTranspose.conjTranspose *ᵥ Pi.single i 1 = ζ i
      rw [Matrix.conjTranspose_conjTranspose, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      change (Pi.basisFun ℂ n).equiv ζ (Equiv.refl n) (Pi.single i 1) = ζ i
      rw [← Pi.basisFun_apply, Module.Basis.equiv_apply, Equiv.refl_apply]
    refine ⟨s, hs_unit, (stdUnitsBasis n).ext fun ⟨i, j⟩ ↦ ?_⟩
    rw [stdUnitsBasis_apply, paulsenShultzC_stdBasis, hB i j, ← ketBra_single_single,
      adMap_ketBra, hvec i, hvec j]
  · rintro ⟨s, ⟨u, rfl⟩, hC⟩
    let M₁ : Matrix n n ℂ := (ofMatrix.symm (u : CStarMatrix n n ℂ)).conjTranspose
    let M₂ : Matrix n n ℂ := (ofMatrix.symm (↑u⁻¹ : CStarMatrix n n ℂ)).conjTranspose
    have hM₁₂ : M₁ * M₂ = 1 := by
      rw [← Matrix.conjTranspose_mul]
      have hm := congrArg ofMatrixRingEquiv.symm (Units.inv_mul u)
      rw [map_mul, map_one] at hm
      change (ofMatrixRingEquiv.symm (↑u⁻¹ : CStarMatrix n n ℂ) *
        ofMatrixRingEquiv.symm (u : CStarMatrix n n ℂ))ᴴ = 1
      rw [hm, Matrix.conjTranspose_one]
    have hM₂₁ : M₂ * M₁ = 1 := by
      rw [← Matrix.conjTranspose_mul]
      have hm := congrArg ofMatrixRingEquiv.symm (Units.mul_inv u)
      rw [map_mul, map_one] at hm
      change (ofMatrixRingEquiv.symm (u : CStarMatrix n n ℂ) *
        ofMatrixRingEquiv.symm (↑u⁻¹ : CStarMatrix n n ℂ))ᴴ = 1
      rw [hm, Matrix.conjTranspose_one]
    let e : (n → ℂ) ≃ₗ[ℂ] (n → ℂ) :=
      LinearEquiv.ofLinearMap M₁.mulVecLin M₂.mulVecLin
        (by rw [← Matrix.mulVecLin_mul, hM₁₂, Matrix.mulVecLin_one])
        (by rw [← Matrix.mulVecLin_mul, hM₂₁, Matrix.mulVecLin_one])
    let ζ : Module.Basis n ℂ (n → ℂ) := (Pi.basisFun ℂ n).map e
    refine ⟨ζ, fun i j ↦ ?_⟩
    have hζ (k : n) : ζ k = M₁ *ᵥ Pi.single k 1 := by
      change M₁ *ᵥ (Pi.basisFun ℂ n k) = M₁ *ᵥ Pi.single k 1
      rw [Pi.basisFun_apply]
    rw [← paulsenShultzC_stdBasis B i j, hC, ← ketBra_single_single, adMap_ketBra, ← hζ i,
      ← hζ j]

/-- Every pointwise ket-bra basis family $B_{(i, j)} = |\zeta_i\rangle\langle\zeta_j|$ associated to
a $\mathbb{C}$-basis $\zeta$ of $\mathbb{C}^n$ satisfies the Paulsen–Shultz Choi correspondence:
for every $m \ge 1$ and $\varphi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$, $\varphi$ is completely
positive iff $0 \le C^{\mathcal{B}}_\varphi$. -/
theorem paulsenShultz_choi_correspondence_of_exists_basis_ketBra
    {n : Type*} [Fintype n] (B : (n × n) → CStarMatrix n n ℂ)
    (hB : ∃ ζ : Module.Basis n ℂ (n → ℂ), ∀ i j : n, B (i, j) = ketBra (ζ i) (ζ j)) :
    ∀ (m : ℕ) [NeZero m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
      IsCompletelyPositive φ ↔ 0 ≤ basisChoi B φ := by
  classical
  obtain ⟨ζ, hζ⟩ := hB
  have h4 : ∃ (ξ η : Module.Basis n ℂ (n → ℂ)),
      ∑ i : n, ∑ j : n, tensorProd (B (i, j)) (B (i, j)) =
        ∑ i : n, ∑ j : n, tensorProd (ketBra (ξ i) (ξ j)) (ketBra (η i) (η j)) :=
    ⟨ζ, ζ, by simp_rw [hζ]⟩
  exact ((paulsenShultz_family_tfae B).out 4 1).mp h4

/-- Repaired four-way Paulsen–Shultz basis characterization: when $\mathcal{B}$ is a
$\mathbb{C}$-basis of $M_n(\mathbb{C})$ whose basis-change operator $C_{\mathcal{B}}$ is completely
positive, the following are equivalent:
1. for every $m \ge 1$ and $\varphi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$, $\varphi$ is completely
   positive iff $0 \le C^{\mathcal{B}}_\varphi$;
2. $M_{\mathcal{B}} = \mathrm{Ad}_s$ for some invertible matrix $s \in M_n(\mathbb{C})^\times$;
3. $M_{\mathcal{B}} = \mathrm{Ad}_s$ for some matrix $s \in M_n(\mathbb{C})$;
4. there exists a $\mathbb{C}$-basis $\zeta$ of $\mathbb{C}^n$ such that
   $B_{(i, j)} = |\zeta_i\rangle\langle\zeta_j|$ for all $i, j \in n$. -/
theorem paulsenShultz_basis_ketBra_tfae_of_isCompletelyPositive
    {n : Type*} [Fintype n] [DecidableEq n]
    (B : Module.Basis (n × n) ℂ (CStarMatrix n n ℂ))
    (hcp : IsCompletelyPositive (paulsenShultzC B)) :
    List.TFAE
      [ ∀ (m : ℕ) [NeZero m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
          IsCompletelyPositive φ ↔ 0 ≤ basisChoi B φ,
        ∃ s : CStarMatrix n n ℂ, IsUnit s ∧ paulsenShultzM B = adMap s,
        ∃ s : CStarMatrix n n ℂ, paulsenShultzM B = adMap s,
        ∃ ζ : Module.Basis n ℂ (n → ℂ), ∀ i j : n, B (i, j) = ketBra (ζ i) (ζ j) ] := by
  have hbas := paulsenShultz_basis_tfae B
  tfae_have 1 ↔ 2 := hbas.out 1 2
  tfae_have 2 ↔ 3 := hbas.out 2 3
  tfae_have 4 → 1 := paulsenShultz_choi_correspondence_of_exists_basis_ketBra B
  tfae_have 2 → 4 := by
    rintro ⟨s, ⟨u, rfl⟩, hM⟩
    let τ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ :=
      (paulsenShultzCT B).comp (adMap (↑u⁻¹ : CStarMatrix n n ℂ))
    have hcp_CT : IsCompletelyPositive (paulsenShultzCT B) := by
      rw [paulsenShultzCT_eq_transposeDual, isCompletelyPositive_transposeDual_iff]
      exact hcp
    have hcp_τ : IsCompletelyPositive τ := hcp_CT.comp (isCompletelyPositive_adMap _)
    have hCτ : (paulsenShultzC B).comp τ = LinearMap.id := by
      rw [← LinearMap.comp_assoc, ← paulsenShultzM_def, hM, adMap_comp_adMap, Units.inv_mul,
        adMap_one]
    have hτC : τ.comp (paulsenShultzC B) = LinearMap.id := by
      ext x : 1
      exact (bijective_paulsenShultzC B).1 (DFunLike.congr_fun hCτ (paulsenShultzC B x))
    have hcoi : IsCompleteOrderIso (paulsenShultzC B) :=
      (isCompleteOrderIso_iff_exists_inv (paulsenShultzC B)).mpr ⟨hcp, τ, hcp_τ, hCτ, hτC⟩
    exact (exists_basis_ketBra_iff_isCompleteOrderIso_paulsenShultzC B).mpr hcoi
  tfae_finish

end PaulsenShultzCharacterizations

end Papers.arxiv_2206_09324
