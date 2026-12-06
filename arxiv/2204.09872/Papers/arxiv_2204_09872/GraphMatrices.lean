module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakshith B. R., B. J. Manjunatha,
   "Reciprocal distance energy of complete multipartite graphs", arXiv:2204.09872 (v1),
   https://arxiv.org/abs/2204.09872v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SeidelSwitching
public import PaperLib.LinearAlgebra.TraceNorm.RegularBlock
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Graph Distance Matrices, Energies, and Spectral Bounds

Formalization under standard Lean axioms of the spectral preliminaries from Section 1 and
Lemmas 2.1–2.2 of Rakshith B. R. and B. J. Manjunatha, *Reciprocal distance energy of complete
multipartite graphs*, `arXiv:2204.09872v1`.

## Main declarations

- **Negative eigenvalue sum and trace-norm identity**: `negEigenvalueSum`,
  `negEigenvalueSum_def`, `negEigenvalueSum_nonpos`, `negEigenvalueSum_eq_zero_of_posSemidef`,
  `traceNorm_eq_neg_two_mul_negEigenvalueSum`.
- **Reciprocal distance matrix and graph distance energies**: `reciprocalDistanceMatrix`,
  `reciprocalDistanceEnergy`, `reciprocalDistanceSpectralRadius`, `distanceEnergy`,
  `seidelEnergy`, `complementaryDistanceMatrix`, `complementaryDistanceEnergy`,
  `reciprocalComplementaryDistanceMatrix`, `reciprocalComplementaryDistanceEnergy`.
- **Ostrowski's quantitative law of inertia and Weyl's additive inequalities**:
  `exists_ostrowski_theta`, `exists_ostrowski_theta_real`, `weyl_eigenvalues₀_add_lower`,
  `weyl_eigenvalues₀_add_upper`.

## Source correspondence

- Equation (2.1) (lines 125–128): `negEigenvalueSum`,
  `traceNorm_eq_neg_two_mul_negEigenvalueSum`.
- Lemma 2.1 (lines 108–111): `exists_ostrowski_theta`, `exists_ostrowski_theta_real`.
- Lemma 2.2 (lines 113–116): `weyl_eigenvalues₀_add_lower`, `weyl_eigenvalues₀_add_upper`.
-/

public section

open scoped Matrix Polynomial InnerProductSpace ComplexOrder

namespace Papers.arxiv_2204_09872

/-! ### 1. Negative Eigenvalue Sum and Trace-Zero Energy Formula -/

section NegEigenvalueSum

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]

/-- The sum $S^-(H)$ of all negative eigenvalues of a Hermitian matrix $H$ over `𝕜`, counted with
multiplicity. -/
@[nolint defsWithUnderscore]
noncomputable def negEigenvalueSum {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) : ℝ :=
  let := Classical.decEq ι
  ∑ i : Fin (Fintype.card ι), min (hH.eigenvalues₀ i) 0

/-- Definitional expansion of `negEigenvalueSum` under any `DecidableEq ι` instance. -/
theorem negEigenvalueSum_def [DecidableEq ι] {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) :
    negEigenvalueSum hH = ∑ i : Fin (Fintype.card ι), min (hH.eigenvalues₀ i) 0 := by
  unfold negEigenvalueSum
  have hd : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _
  rw [hd]

/-- Equivalently, `negEigenvalueSum hH` equals the sum over the matrix index type `ι` of
`min (hH.eigenvalues i) 0`. -/
theorem negEigenvalueSum_eq_sum_eigenvalues [DecidableEq ι] {H : Matrix ι ι 𝕜}
    (hH : H.IsHermitian) :
    negEigenvalueSum hH = ∑ i : ι, min (hH.eigenvalues i) 0 := by
  rw [negEigenvalueSum_def]
  exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
    fun i ↦ min (hH.eigenvalues₀ i) 0).symm

/-- Equivalently, for a real Hermitian matrix `H`, `negEigenvalueSum hH` equals the sum of
`min x 0` over the root multiset of `H.charpoly`. -/
theorem negEigenvalueSum_eq_multiset_roots [DecidableEq ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) :
    negEigenvalueSum hH = (H.charpoly.roots.map fun x ↦ min x 0).sum := by
  rw [negEigenvalueSum_eq_sum_eigenvalues, hH.roots_charpoly_eq_eigenvalues, Multiset.map_map,
    Finset.sum_eq_multiset_sum]
  rfl

/-- The sum of negative eigenvalues of any Hermitian matrix is nonpositive. -/
theorem negEigenvalueSum_nonpos {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) :
    negEigenvalueSum hH ≤ 0 := by
  classical
  rw [negEigenvalueSum_def]
  exact Finset.sum_nonpos fun _ _ ↦ min_le_right _ 0

/-- For a positive-semidefinite matrix, the sum of negative eigenvalues vanishes. -/
theorem negEigenvalueSum_eq_zero_of_posSemidef {H : Matrix ι ι 𝕜} (hH : H.PosSemidef) :
    negEigenvalueSum hH.isHermitian = 0 := by
  classical
  rw [negEigenvalueSum_def]
  refine Finset.sum_eq_zero fun i _ ↦ min_eq_right (hH.eigenvalues₀_nonneg i)

/-- For any Hermitian matrix $H$ with $\mathrm{trace}(H) = 0$, its matrix energy (trace norm)
satisfies $\mathcal{E}(H) = -2 S^-(H)$. -/
theorem traceNorm_eq_neg_two_mul_negEigenvalueSum {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (htr : H.trace = 0) :
    H.traceNorm = -2 * negEigenvalueSum hH := by
  classical
  have hsum_eig : ∑ i : ι, hH.eigenvalues i = 0 := by
    have hre := congrArg RCLike.re hH.trace_eq_sum_eigenvalues
    rw [htr, map_zero, map_sum] at hre
    simpa using hre.symm
  rw [hH.traceNorm_eq_sum_abs_eigenvalues, negEigenvalueSum_eq_sum_eigenvalues]
  have hpoint : ∀ x : ℝ, |x| = x - 2 * min x 0 := fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · rw [abs_of_nonpos hx, min_eq_left hx]; ring
    · rw [abs_of_pos hx, min_eq_right hx.le]; ring
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_eig, zero_sub, neg_mul]

end NegEigenvalueSum

/-! ### 2. Reciprocal Distance Matrix and Graph Distance Energies -/

section GraphMatricesAndEnergies

/-- The **reciprocal distance matrix** (Harary matrix) $RD(G)$ of a simple graph $G$, with
diagonal entries $0$ and off-diagonal $(u, v)$-entry $(d_G(u, v))^{-1}$. -/
@[nolint defsWithUnderscore]
noncomputable def reciprocalDistanceMatrix {V : Type*} (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ @ite ℝ (u = v) (Classical.propDecidable _) 0 (G.dist u v : ℝ)⁻¹

/-- Definitional expansion of `reciprocalDistanceMatrix`. -/
theorem reciprocalDistanceMatrix_def {V : Type*} (G : SimpleGraph V) :
    reciprocalDistanceMatrix G =
      Matrix.of fun u v ↦ @ite ℝ (u = v) (Classical.propDecidable _) 0 (G.dist u v : ℝ)⁻¹ :=
  by rfl

@[simp, grind =]
theorem reciprocalDistanceMatrix_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u v : V) :
    reciprocalDistanceMatrix G u v = if u = v then 0 else (G.dist u v : ℝ)⁻¹ := by
  simp only [reciprocalDistanceMatrix, Matrix.of_apply]
  congr 1

@[simp]
theorem reciprocalDistanceMatrix_self {V : Type*} (G : SimpleGraph V) (u : V) :
    reciprocalDistanceMatrix G u u = 0 := by
  classical
  simp

theorem reciprocalDistanceMatrix_of_ne {V : Type*} (G : SimpleGraph V) {u v : V} (h : u ≠ v) :
    reciprocalDistanceMatrix G u v = (G.dist u v : ℝ)⁻¹ := by
  classical
  simp [h]

theorem reciprocalDistanceMatrix_of_adj {V : Type*} (G : SimpleGraph V) {u v : V}
    (hadj : G.Adj u v) :
    reciprocalDistanceMatrix G u v = 1 := by
  rw [reciprocalDistanceMatrix_of_ne G hadj.ne, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
  norm_num

theorem reciprocalDistanceMatrix_nonneg {V : Type*} (G : SimpleGraph V) (u v : V) :
    0 ≤ reciprocalDistanceMatrix G u v := by
  classical
  rw [reciprocalDistanceMatrix_apply]
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)

/-- In a connected simple graph, every off-diagonal entry of `reciprocalDistanceMatrix G` is
strictly positive. -/
theorem Connected.reciprocalDistanceMatrix_pos_of_ne {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (hne : u ≠ v) :
    0 < reciprocalDistanceMatrix G u v := by
  rw [reciprocalDistanceMatrix_of_ne G hne]
  exact inv_pos.mpr (Nat.cast_pos.mpr (hG.pos_dist_of_ne hne))

/-- The reciprocal distance matrix of any simple graph is symmetric. -/
theorem isSymm_reciprocalDistanceMatrix {V : Type*} (G : SimpleGraph V) :
    (reciprocalDistanceMatrix G).IsSymm := by
  classical
  ext u v
  simp only [Matrix.transpose_apply, reciprocalDistanceMatrix_apply, eq_comm, G.dist_comm]

/-- The reciprocal distance matrix of any simple graph is Hermitian. -/
theorem isHermitian_reciprocalDistanceMatrix {V : Type*} (G : SimpleGraph V) :
    (reciprocalDistanceMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_reciprocalDistanceMatrix G)

@[simp]
theorem trace_reciprocalDistanceMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (reciprocalDistanceMatrix G).trace = 0 := by
  simp [Matrix.trace]

/-- Graph isomorphisms transport `reciprocalDistanceMatrix` by `Matrix.reindex`. -/
theorem Iso.reindex_reciprocalDistanceMatrix {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    Matrix.reindex e.toEquiv e.toEquiv (reciprocalDistanceMatrix G) =
      reciprocalDistanceMatrix H := by
  classical
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, reciprocalDistanceMatrix_apply,
    e.toEquiv.symm.injective.eq_iff]
  split_ifs with huv
  · rfl
  · exact congrArg (fun d : ℕ ↦ (d : ℝ)⁻¹) (e.symm.dist_eq u v)

/-- Graph isomorphisms preserve the ordered eigenvalues `eigenvalues₀` of
`reciprocalDistanceMatrix`. -/
theorem Iso.eigenvalues₀_reciprocalDistanceMatrix_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (isHermitian_reciprocalDistanceMatrix G).eigenvalues₀ =
      (isHermitian_reciprocalDistanceMatrix H).eigenvalues₀ ∘
        finCongr (Fintype.card_congr e.toEquiv) := by
  have hchar : (reciprocalDistanceMatrix G).charpoly = (reciprocalDistanceMatrix H).charpoly := by
    rw [← Iso.reindex_reciprocalDistanceMatrix e, Matrix.charpoly_reindex]
  have hlist :
      List.ofFn (isHermitian_reciprocalDistanceMatrix G).eigenvalues₀ =
        List.ofFn (isHermitian_reciprocalDistanceMatrix H).eigenvalues₀ := by
    rw [← (isHermitian_reciprocalDistanceMatrix G).sort_roots_charpoly_eq_eigenvalues₀,
      ← (isHermitian_reciprocalDistanceMatrix H).sort_roots_charpoly_eq_eigenvalues₀, hchar]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (isHermitian_reciprocalDistanceMatrix H).eigenvalues₀ (Fin.ext rfl))

/-- The **reciprocal distance spectral radius** (largest eigenvalue $\lambda_1(RD(G))$) of a finite
simple graph $G$, equal to `0` on an empty vertex set and `(isHermitian_reciprocalDistanceMatrix
G).eigenvalues₀ ⟨0, _⟩` when `Nonempty V`. -/
@[nolint defsWithUnderscore]
noncomputable def reciprocalDistanceSpectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ℝ :=
  (isSymm_reciprocalDistanceMatrix G).maxEigenvalue

/-- Definitional expansion of `reciprocalDistanceSpectralRadius`. -/
theorem reciprocalDistanceSpectralRadius_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    reciprocalDistanceSpectralRadius G = (isSymm_reciprocalDistanceMatrix G).maxEigenvalue :=
  by rfl

/-- On a nonempty finite vertex set, `reciprocalDistanceSpectralRadius G` coincides with the top
sorted eigenvalue `(isHermitian_reciprocalDistanceMatrix G).eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem reciprocalDistanceSpectralRadius_eq_eigenvalues₀_zero {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    reciprocalDistanceSpectralRadius G =
      (isHermitian_reciprocalDistanceMatrix G).eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  (isSymm_reciprocalDistanceMatrix G).maxEigenvalue_eq_eigenvalues₀_zero

/-- Isomorphic finite simple graphs have equal `reciprocalDistanceSpectralRadius`. -/
theorem Iso.reciprocalDistanceSpectralRadius_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    reciprocalDistanceSpectralRadius G = reciprocalDistanceSpectralRadius H := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [reciprocalDistanceSpectralRadius_def, reciprocalDistanceSpectralRadius_def,
      Matrix.IsSymm.maxEigenvalue_def, Matrix.IsSymm.maxEigenvalue_def,
      Set.range_eq_empty, Set.range_eq_empty]
  · have : Nonempty V := ⟨v₀⟩
    have : Nonempty W := ⟨e v₀⟩
    rw [reciprocalDistanceSpectralRadius_eq_eigenvalues₀_zero,
      reciprocalDistanceSpectralRadius_eq_eigenvalues₀_zero,
      Iso.eigenvalues₀_reciprocalDistanceMatrix_eq e]
    rfl

/-- The **reciprocal distance energy** (Harary energy) $\mathcal{E}_{RD}(G)$ of a finite simple
graph $G$, defined as the matrix energy `(reciprocalDistanceMatrix G).traceNorm`. -/
@[nolint defsWithUnderscore]
noncomputable def reciprocalDistanceEnergy {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (reciprocalDistanceMatrix G).traceNorm

/-- Definitional expansion of `reciprocalDistanceEnergy`. -/
theorem reciprocalDistanceEnergy_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    reciprocalDistanceEnergy G = (reciprocalDistanceMatrix G).traceNorm :=
  by rfl

/-- Spectral formula $\mathcal{E}_{RD}(G) = \sum_{i=1}^n |\lambda_i(RD(G))|$ for
`reciprocalDistanceEnergy`. -/
theorem reciprocalDistanceEnergy_eq_sum_abs_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    reciprocalDistanceEnergy G =
      ∑ i : Fin (Fintype.card V), |(isHermitian_reciprocalDistanceMatrix G).eigenvalues₀ i| :=
  (isHermitian_reciprocalDistanceMatrix G).traceNorm_eq_sum_abs_eigenvalues₀

/-- Nonnegativity of `reciprocalDistanceEnergy`. -/
theorem reciprocalDistanceEnergy_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ reciprocalDistanceEnergy G :=
  (reciprocalDistanceMatrix G).traceNorm_nonneg

/-- Isomorphic finite simple graphs have equal reciprocal distance energy. -/
theorem Iso.reciprocalDistanceEnergy_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    reciprocalDistanceEnergy G = reciprocalDistanceEnergy H := by
  rw [reciprocalDistanceEnergy_def, reciprocalDistanceEnergy_def,
    ← Iso.reindex_reciprocalDistanceMatrix e, Matrix.traceNorm_reindex]

/-- The **distance energy** $\mathcal{E}_D(G)$ of a finite simple graph $G$, defined as the matrix
energy `(G.distanceMatrix ℝ).traceNorm`. -/
@[nolint defsWithUnderscore]
noncomputable def distanceEnergy {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.distanceMatrix ℝ).traceNorm

/-- Definitional expansion of `distanceEnergy`. -/
theorem distanceEnergy_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    distanceEnergy G = (G.distanceMatrix ℝ).traceNorm :=
  by rfl

/-- The **Seidel energy** $\mathcal{E}_S(G)$ of a finite simple graph $G$, defined as the matrix
energy `(G.seidelMatrix ℝ).traceNorm`. -/
@[nolint defsWithUnderscore]
noncomputable def seidelEnergy {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (G.seidelMatrix ℝ).traceNorm

/-- Definitional expansion of `seidelEnergy`. -/
theorem seidelEnergy_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    seidelEnergy G = (G.seidelMatrix ℝ).traceNorm :=
  by rfl

/-- The **complementary distance matrix** $CD(G)$ of a simple graph $G$, with diagonal entries $0$
and off-diagonal $(u, v)$-entry $1 + \mathrm{diam}(G) - d_G(u, v)$. -/
@[nolint defsWithUnderscore]
noncomputable def complementaryDistanceMatrix {V : Type*} (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    @ite ℝ (u = v) (Classical.propDecidable _) 0 ((1 : ℝ) + (G.diam : ℝ) - (G.dist u v : ℝ))

/-- Definitional expansion of `complementaryDistanceMatrix`. -/
theorem complementaryDistanceMatrix_def {V : Type*} (G : SimpleGraph V) :
    complementaryDistanceMatrix G =
      Matrix.of fun u v ↦
        @ite ℝ (u = v) (Classical.propDecidable _) 0
          ((1 : ℝ) + (G.diam : ℝ) - (G.dist u v : ℝ)) :=
  by rfl

@[simp, grind =]
theorem complementaryDistanceMatrix_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (u v : V) :
    complementaryDistanceMatrix G u v =
      if u = v then 0 else (1 : ℝ) + (G.diam : ℝ) - (G.dist u v : ℝ) := by
  simp only [complementaryDistanceMatrix, Matrix.of_apply]
  congr 1

/-- The complementary distance matrix of any simple graph is symmetric. -/
theorem isSymm_complementaryDistanceMatrix {V : Type*} (G : SimpleGraph V) :
    (complementaryDistanceMatrix G).IsSymm := by
  classical
  ext u v
  simp only [Matrix.transpose_apply, complementaryDistanceMatrix_apply, eq_comm, G.dist_comm]

/-- The complementary distance matrix of any simple graph is Hermitian. -/
theorem isHermitian_complementaryDistanceMatrix {V : Type*} (G : SimpleGraph V) :
    (complementaryDistanceMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_complementaryDistanceMatrix G)

/-- The **complementary distance energy** $\mathcal{E}_{CD}(G)$ of a finite simple graph $G$,
defined as `(complementaryDistanceMatrix G).traceNorm`. -/
@[nolint defsWithUnderscore]
noncomputable def complementaryDistanceEnergy {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (complementaryDistanceMatrix G).traceNorm

/-- Definitional expansion of `complementaryDistanceEnergy`. -/
theorem complementaryDistanceEnergy_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    complementaryDistanceEnergy G = (complementaryDistanceMatrix G).traceNorm :=
  by rfl

/-- The **reciprocal complementary distance matrix** $RCD(G)$ of a simple graph $G$, with diagonal
entries $0$ and off-diagonal $(u, v)$-entry $(1 + \mathrm{diam}(G) - d_G(u, v))^{-1}$. -/
@[nolint defsWithUnderscore]
noncomputable def reciprocalComplementaryDistanceMatrix {V : Type*} (G : SimpleGraph V) :
    Matrix V V ℝ :=
  Matrix.of fun u v ↦
    @ite ℝ (u = v) (Classical.propDecidable _) 0
      ((1 : ℝ) + (G.diam : ℝ) - (G.dist u v : ℝ))⁻¹

/-- Definitional expansion of `reciprocalComplementaryDistanceMatrix`. -/
theorem reciprocalComplementaryDistanceMatrix_def {V : Type*} (G : SimpleGraph V) :
    reciprocalComplementaryDistanceMatrix G =
      Matrix.of fun u v ↦
        @ite ℝ (u = v) (Classical.propDecidable _) 0
          ((1 : ℝ) + (G.diam : ℝ) - (G.dist u v : ℝ))⁻¹ :=
  by rfl

@[simp, grind =]
theorem reciprocalComplementaryDistanceMatrix_apply {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v : V) :
    reciprocalComplementaryDistanceMatrix G u v =
      if u = v then 0 else ((1 : ℝ) + (G.diam : ℝ) - (G.dist u v : ℝ))⁻¹ := by
  simp only [reciprocalComplementaryDistanceMatrix, Matrix.of_apply]
  congr 1

/-- The reciprocal complementary distance matrix of any simple graph is symmetric. -/
theorem isSymm_reciprocalComplementaryDistanceMatrix {V : Type*} (G : SimpleGraph V) :
    (reciprocalComplementaryDistanceMatrix G).IsSymm := by
  classical
  ext u v
  simp only [Matrix.transpose_apply, reciprocalComplementaryDistanceMatrix_apply, eq_comm,
    G.dist_comm]

/-- The reciprocal complementary distance matrix of any simple graph is Hermitian. -/
theorem isHermitian_reciprocalComplementaryDistanceMatrix {V : Type*} (G : SimpleGraph V) :
    (reciprocalComplementaryDistanceMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_reciprocalComplementaryDistanceMatrix G)

/-- The **reciprocal complementary distance energy** $\mathcal{E}_{RCD}(G)$ of a finite simple
graph $G$, defined as `(reciprocalComplementaryDistanceMatrix G).traceNorm`. -/
@[nolint defsWithUnderscore]
noncomputable def reciprocalComplementaryDistanceEnergy {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℝ :=
  (reciprocalComplementaryDistanceMatrix G).traceNorm

/-- Definitional expansion of `reciprocalComplementaryDistanceEnergy`. -/
theorem reciprocalComplementaryDistanceEnergy_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    reciprocalComplementaryDistanceEnergy G =
      (reciprocalComplementaryDistanceMatrix G).traceNorm :=
  by rfl

end GraphMatricesAndEnergies

/-! ### 3. Ostrowski's Quantitative Law of Inertia and Weyl's Inequalities -/

section OstrowskiAndWeyl

/-- Helper: for a real matrix $S$, $(S_{\mathbb{C}})^T = (S_{\mathbb{C}})^H$. -/
private lemma transpose_map_ofReal_eq_conjTranspose {ι : Type*} (S : Matrix ι ι ℝ) :
    (S.map Complex.ofReal)ᵀ = (S.map Complex.ofReal)ᴴ := by
  ext i j
  simp [Complex.conj_ofReal]

/-- If $A$ is complex Hermitian and $S$ is real, then $S_{\mathbb{C}}^T A S_{\mathbb{C}}$ is
Hermitian. -/
theorem isHermitian_transpose_map_ofReal_mul {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (S : Matrix ι ι ℝ) :
    ((S.map Complex.ofReal)ᵀ * A * S.map Complex.ofReal).IsHermitian := by
  rw [transpose_map_ofReal_eq_conjTranspose]
  have h := Matrix.isHermitian_mul_mul_conjTranspose (S.map Complex.ofReal)ᴴ hA
  simpa [Matrix.conjTranspose_conjTranspose] using h

/-- For any real matrix $S$, $S^T S$ is Hermitian. -/
theorem isHermitian_transpose_mul_self_real {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ) :
    (Sᵀ * S).IsHermitian := by
  simpa using (Matrix.posSemidef_conjTranspose_mul_self S).isHermitian

/-- Mapping a real Hermitian matrix to `ℂ` via `Complex.ofReal` preserves `eigenvalues₀`. -/
private lemma eigenvalues₀_map_ofReal_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hMR : M.IsHermitian) (hMC : (M.map Complex.ofReal).IsHermitian) :
    hMC.eigenvalues₀ = hMR.eigenvalues₀ := by
  have hchar : (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map M Complex.ofRealHom
  have hprod : (M.map Complex.ofReal).charpoly =
      ∏ k : ι, (Polynomial.X - Polynomial.C ((hMR.eigenvalues k : ℝ) : ℂ)) := by
    rw [hchar, hMR.charpoly_eq, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp
  have hprod_roots :
      (∏ k : ι, (Polynomial.X - Polynomial.C ((hMR.eigenvalues k : ℝ) : ℂ))).roots =
        Multiset.map (fun k : ι ↦ ((hMR.eigenvalues k : ℝ) : ℂ)) Finset.univ.val := by
    have haux : ∀ s : Finset ι,
        (∏ k ∈ s, (Polynomial.X - Polynomial.C ((hMR.eigenvalues k : ℝ) : ℂ))).roots =
          Multiset.map (fun k : ι ↦ ((hMR.eigenvalues k : ℝ) : ℂ)) s.val := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hne1 : (Polynomial.X - Polynomial.C ((hMR.eigenvalues a : ℝ) : ℂ)) ≠ 0 :=
          Polynomial.X_sub_C_ne_zero _
        have hne2 : (∏ k ∈ s, (Polynomial.X - Polynomial.C
            ((hMR.eigenvalues k : ℝ) : ℂ))) ≠ 0 :=
          (Polynomial.monic_prod_of_monic s _ fun k _ ↦ Polynomial.monic_X_sub_C _).ne_zero
        rw [Finset.prod_insert ha, Polynomial.roots_mul (mul_ne_zero hne1 hne2),
          Polynomial.roots_X_sub_C, ih, Finset.insert_val_of_notMem ha, Multiset.map_cons,
          Multiset.singleton_add]
    exact haux Finset.univ
  have hsortC := hMC.sort_roots_charpoly_eq_eigenvalues₀
  have hsortR := hMR.sort_roots_charpoly_eq_eigenvalues₀
  have hms : Multiset.map (RCLike.re : ℂ → ℝ) (M.map Complex.ofReal).charpoly.roots =
      Multiset.map (RCLike.re : ℝ → ℝ) M.charpoly.roots := by
    rw [hprod, hprod_roots, hMR.roots_charpoly_eq_eigenvalues, Multiset.map_map, Multiset.map_map]
    rfl
  have hlist : List.ofFn hMC.eigenvalues₀ = List.ofFn hMR.eigenvalues₀ := by
    rw [← hsortC, ← hsortR, hms]
  funext k
  have hget := congrArg (fun l : List ℝ ↦ l[k.val]?) hlist
  have hk' : k.val < Fintype.card ι := k.isLt
  simp only [List.getElem?_ofFn, hk', ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg _ (Fin.ext rfl))

private lemma quadratic_bounds_transpose_mul_self {n : ℕ} (hn : 0 < n)
    (S : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ = 1) :
    (isHermitian_transpose_mul_self_real S).eigenvalues₀
        ⟨n - 1, by have hc := Fintype.card_fin n; omega⟩ ≤
        ‖Matrix.toEuclideanLin (S.map Complex.ofReal) z‖ ^ 2 ∧
      ‖Matrix.toEuclideanLin (S.map Complex.ofReal) z‖ ^ 2 ≤
        (isHermitian_transpose_mul_self_real S).eigenvalues₀
          ⟨0, by have hc := Fintype.card_fin n; omega⟩ := by
  let SC : Matrix (Fin n) (Fin n) ℂ := S.map Complex.ofReal
  let P : Matrix (Fin n) (Fin n) ℂ := (Sᵀ * S).map Complex.ofReal
  have hP_eq : P = SCᴴ * SC := by
    ext i j
    simp [P, SC, Matrix.mul_apply, Complex.conj_ofReal]
  have hPH : P.IsHermitian := by
    rw [hP_eq]
    exact (Matrix.posSemidef_conjTranspose_mul_self SC).isHermitian
  have heig_eq : hPH.eigenvalues₀ = (isHermitian_transpose_mul_self_real S).eigenvalues₀ :=
    eigenvalues₀_map_ofReal_eq (Sᵀ * S) (isHermitian_transpose_mul_self_real S) hPH
  have hTP : (Matrix.toEuclideanLin P).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hPH
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  have hquad : RCLike.re ⟪Matrix.toEuclideanLin P z, z⟫_ℂ =
      ‖Matrix.toEuclideanLin SC z‖ ^ 2 := by
    have hmul : Matrix.toEuclideanLin P z =
        (Matrix.toEuclideanLin SC).adjoint (Matrix.toEuclideanLin SC z) := by
      rw [hP_eq, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.toEuclideanLin_eq_toLin_orthonormal,
        Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℂ).toBasis,
        LinearMap.comp_apply]
    rw [hmul, LinearMap.adjoint_inner_left]
    exact inner_self_eq_norm_sq (Matrix.toEuclideanLin SC z)
  have hexp := hTP.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hfin z
  have hsum_sq : ∑ j : Fin (Fintype.card (Fin n)),
      ‖(hTP.eigenvectorBasis hfin).repr z j‖ ^ 2 = 1 := by
    calc ∑ j : Fin (Fintype.card (Fin n)), ‖(hTP.eigenvectorBasis hfin).repr z j‖ ^ 2
        = ‖(hTP.eigenvectorBasis hfin).repr z‖ ^ 2 :=
          (EuclideanSpace.norm_sq_eq _).symm
      _ = ‖z‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = 1 := by rw [hz, one_pow]
  let idx_min : Fin (Fintype.card (Fin n)) := ⟨n - 1, by have hc := Fintype.card_fin n; omega⟩
  let idx_max : Fin (Fintype.card (Fin n)) := ⟨0, by have hc := Fintype.card_fin n; omega⟩
  have hlo : hPH.eigenvalues₀ idx_min ≤ RCLike.re ⟪Matrix.toEuclideanLin P z, z⟫_ℂ := by
    calc hPH.eigenvalues₀ idx_min
        = hPH.eigenvalues₀ idx_min *
            ∑ j : Fin (Fintype.card (Fin n)), ‖(hTP.eigenvectorBasis hfin).repr z j‖ ^ 2 := by
          rw [hsum_sq, mul_one]
      _ = ∑ j : Fin (Fintype.card (Fin n)),
            hPH.eigenvalues₀ idx_min * ‖(hTP.eigenvectorBasis hfin).repr z j‖ ^ 2 :=
          Finset.mul_sum ..
      _ ≤ ∑ j : Fin (Fintype.card (Fin n)),
            hTP.eigenvalues hfin j * ‖(hTP.eigenvectorBasis hfin).repr z j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hj : j ≤ idx_min := Fin.le_def.mpr (by
            have _hj := j.isLt
            have hc := Fintype.card_fin n
            dsimp [idx_min]
            omega)
          exact hPH.eigenvalues₀_antitone hj
      _ = RCLike.re ⟪Matrix.toEuclideanLin P z, z⟫_ℂ := hexp.symm
  have hhi : RCLike.re ⟪Matrix.toEuclideanLin P z, z⟫_ℂ ≤ hPH.eigenvalues₀ idx_max := by
    calc RCLike.re ⟪Matrix.toEuclideanLin P z, z⟫_ℂ
        = ∑ j : Fin (Fintype.card (Fin n)),
            hTP.eigenvalues hfin j * ‖(hTP.eigenvectorBasis hfin).repr z j‖ ^ 2 := hexp
      _ ≤ ∑ j : Fin (Fintype.card (Fin n)),
            hPH.eigenvalues₀ idx_max * ‖(hTP.eigenvectorBasis hfin).repr z j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hj : idx_max ≤ j := Fin.le_def.mpr (Nat.zero_le _)
          exact hPH.eigenvalues₀_antitone hj
      _ = hPH.eigenvalues₀ idx_max *
            ∑ j : Fin (Fintype.card (Fin n)), ‖(hTP.eigenvectorBasis hfin).repr z j‖ ^ 2 :=
          (Finset.mul_sum ..).symm
      _ = hPH.eigenvalues₀ idx_max := by rw [hsum_sq, mul_one]
  rw [hquad, heig_eq] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- **Ostrowski's quantitative law of inertia**: for `0 < n`, any complex Hermitian matrix
`A : Matrix (Fin n) (Fin n) ℂ`, any nonsingular real matrix `S : Matrix (Fin n) (Fin n) ℝ`, and
every index `i : Fin (Fintype.card (Fin n))`, there exists `θ : ℝ` between the smallest and
largest eigenvalues of `Sᵀ * S` such that `λᵢ(Sᵀ A S) = θ * λᵢ(A)`. -/
theorem exists_ostrowski_theta {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    (i : Fin (Fintype.card (Fin n))) :
    ∃ θ : ℝ,
      (isHermitian_transpose_mul_self_real S).eigenvalues₀
          ⟨n - 1, by have hc := Fintype.card_fin n; omega⟩ ≤ θ ∧
        θ ≤ (isHermitian_transpose_mul_self_real S).eigenvalues₀
          ⟨0, by have hc := Fintype.card_fin n; omega⟩ ∧
        (isHermitian_transpose_map_ofReal_mul hA S).eigenvalues₀ i =
          θ * hA.eigenvalues₀ i := by
  let hSTS := isHermitian_transpose_mul_self_real S
  let hB := isHermitian_transpose_map_ofReal_mul hA S
  let idx_min : Fin (Fintype.card (Fin n)) := ⟨n - 1, by have hc := Fintype.card_fin n; omega⟩
  let SC : Matrix (Fin n) (Fin n) ℂ := S.map Complex.ofReal
  obtain ⟨uS, rfl⟩ := hS
  let S_inv : Matrix (Fin n) (Fin n) ℝ := ↑(uS⁻¹)
  let SC_inv : Matrix (Fin n) (Fin n) ℂ := S_inv.map Complex.ofReal
  have hSC_mul_inv : SC * SC_inv = 1 := by
    have h1 : (uS.val : Matrix (Fin n) (Fin n) ℝ) * S_inv = 1 := uS.val_inv
    ext p q
    have hpq := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (M p q : ℂ)) h1
    simp only [Matrix.mul_apply, Matrix.one_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] at hpq
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hpq
  have hinv_mul_SC : SC_inv * SC = 1 := by
    have h1 : S_inv * (uS.val : Matrix (Fin n) (Fin n) ℝ) = 1 := uS.inv_val
    ext p q
    have hpq := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (M p q : ℂ)) h1
    simp only [Matrix.mul_apply, Matrix.one_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] at hpq
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hpq
  let L : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    LinearEquiv.ofLinearMap (Matrix.toEuclideanLin SC) (Matrix.toEuclideanLin SC_inv)
      (by
        ext x k
        have := Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℂ).toBasis SC SC_inv
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal] at *
        simpa [hSC_mul_inv] using
          congrFun (congrArg WithLp.ofLp (LinearMap.congr_fun this.symm x)) k)
      (by
        ext x k
        have := Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℂ).toBasis SC_inv SC
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal] at *
        simpa [hinv_mul_SC] using
          congrFun (congrArg WithLp.ofLp (LinearMap.congr_fun this.symm x)) k)
  let TA := Matrix.toEuclideanLin A
  let TB := Matrix.toEuclideanLin ((SC)ᵀ * A * SC)
  have hTA : TA.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hTB : TB.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  have hTB_inner : ∀ z : EuclideanSpace ℂ (Fin n),
      RCLike.re ⟪TB z, z⟫_ℂ = RCLike.re ⟪TA (L z), L z⟫_ℂ := fun z ↦ by
    have h1 : TB z = (Matrix.toEuclideanLin SC).adjoint (TA (Matrix.toEuclideanLin SC z)) := by
      dsimp only [TB, TA]
      rw [transpose_map_ofReal_eq_conjTranspose, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.mul_assoc,
        Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℂ).toBasis,
        Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℂ).toBasis]
      rfl
    rw [h1, LinearMap.adjoint_inner_left]
    rfl
  have hscale_inner : ∀ (r : ℝ) (w : EuclideanSpace ℂ (Fin n)),
      RCLike.re ⟪TA ((r : ℂ) • w), (r : ℂ) • w⟫_ℂ = r ^ 2 * RCLike.re ⟪TA w, w⟫_ℂ := by
    intro r w
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, ← sq]
    exact Complex.re_ofReal_mul (r ^ 2) ⟪TA w, w⟫_ℂ
  obtain ⟨VB, hVB_dim, hVB⟩ := hTB.exists_submodule_forall_unit_eigenvalue_le_re_inner hfin i
  have hLVB_dim : (i : ℕ) + 1 ≤ Module.finrank ℂ (VB.map L.toLinearMap) := by
    rw [LinearEquiv.finrank_map_eq L VB, hVB_dim]
  obtain ⟨y₁, hy₁_mem, hy₁_norm, hy₁_le⟩ :=
    hTA.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank hfin i
      (VB.map L.toLinearMap) hLVB_dim
  obtain ⟨x₁_raw, hx₁_mem, hx₁_eq⟩ := Submodule.mem_map.mp hy₁_mem
  have hx₁_ne : x₁_raw ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx₁_eq
    rw [← hx₁_eq, norm_zero] at hy₁_norm
    exact zero_ne_one hy₁_norm
  let x₁ : EuclideanSpace ℂ (Fin n) := ((‖x₁_raw‖⁻¹ : ℝ) : ℂ) • x₁_raw
  have hx₁_unit : ‖x₁‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₁_ne)]
  have hy₁_col : L x₁ = (‖L x₁‖ : ℂ) • y₁ := by
    have hLraw : L x₁ = ((‖x₁_raw‖⁻¹ : ℝ) : ℂ) • y₁ := by
      calc L x₁ = ((‖x₁_raw‖⁻¹ : ℝ) : ℂ) • L x₁_raw := L.map_smul _ _
        _ = ((‖x₁_raw‖⁻¹ : ℝ) : ℂ) • y₁ := congrArg (((‖x₁_raw‖⁻¹ : ℝ) : ℂ) • ·) hx₁_eq
    have hnorm_eq : ‖L x₁‖ = ‖x₁_raw‖⁻¹ := by
      rw [hLraw, norm_smul, hy₁_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx₁_ne))]
    rw [hnorm_eq, hLraw]
  have hineq1 : hB.eigenvalues₀ i ≤ ‖L x₁‖ ^ 2 * hA.eigenvalues₀ i := by
    have h1 : hB.eigenvalues₀ i ≤ RCLike.re ⟪TB x₁, x₁⟫_ℂ :=
      hVB x₁ (VB.smul_mem _ hx₁_mem) hx₁_unit
    have h2 : RCLike.re ⟪TB x₁, x₁⟫_ℂ = ‖L x₁‖ ^ 2 * RCLike.re ⟪TA y₁, y₁⟫_ℂ :=
      (hTB_inner x₁).trans
        ((congrArg (fun u ↦ RCLike.re ⟪TA u, u⟫_ℂ) hy₁_col).trans (hscale_inner ‖L x₁‖ y₁))
    exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left hy₁_le (sq_nonneg _)))
  have hq₁ := quadratic_bounds_transpose_mul_self hn uS.val x₁ hx₁_unit
  obtain ⟨VA, hVA_dim, hVA⟩ := hTA.exists_submodule_forall_unit_eigenvalue_le_re_inner hfin i
  have hLVA_dim : (i : ℕ) + 1 ≤ Module.finrank ℂ (VA.map L.symm.toLinearMap) := by
    rw [LinearEquiv.finrank_map_eq L.symm VA, hVA_dim]
  obtain ⟨x₂, hx₂_mem, hx₂_unit, hx₂_le⟩ :=
    hTB.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank hfin i
      (VA.map L.symm.toLinearMap) hLVA_dim
  have hLx₂_mem : L x₂ ∈ VA := by
    obtain ⟨w, hw_mem, hw_eq⟩ := Submodule.mem_map.mp hx₂_mem
    have : L x₂ = w := by
      rw [← hw_eq]
      exact L.apply_symm_apply w
    rwa [this]
  have hLx₂_norm_pos : 0 < ‖L x₂‖ := by
    rw [norm_pos_iff]
    intro h0
    have := L.injective (h0.trans (map_zero L).symm)
    rw [this, norm_zero] at hx₂_unit
    exact zero_ne_one hx₂_unit
  let y₂ : EuclideanSpace ℂ (Fin n) := ((‖L x₂‖⁻¹ : ℝ) : ℂ) • L x₂
  have hy₂_unit : ‖y₂‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hLx₂_norm_pos.ne']
  have hy₂_col : L x₂ = (‖L x₂‖ : ℂ) • y₂ := by
    change L x₂ = (‖L x₂‖ : ℂ) • (((‖L x₂‖⁻¹ : ℝ) : ℂ) • L x₂)
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hLx₂_norm_pos.ne', Complex.ofReal_one,
      one_smul]
  have hineq2 : ‖L x₂‖ ^ 2 * hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
    have h1 : hA.eigenvalues₀ i ≤ RCLike.re ⟪TA y₂, y₂⟫_ℂ :=
      hVA y₂ (VA.smul_mem _ hLx₂_mem) hy₂_unit
    have h2 : RCLike.re ⟪TB x₂, x₂⟫_ℂ = ‖L x₂‖ ^ 2 * RCLike.re ⟪TA y₂, y₂⟫_ℂ :=
      (hTB_inner x₂).trans
        ((congrArg (fun u ↦ RCLike.re ⟪TA u, u⟫_ℂ) hy₂_col).trans (hscale_inner ‖L x₂‖ y₂))
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans (h2.symm.trans_le hx₂_le)
  have hq₂ := quadratic_bounds_transpose_mul_self hn uS.val x₂ hx₂_unit
  rcases lt_trichotomy (hA.eigenvalues₀ i) 0 with hneg | hzero | hpos
  · refine ⟨hB.eigenvalues₀ i / hA.eigenvalues₀ i, ?_, ?_, (div_mul_cancel₀ _ hneg.ne).symm⟩
    · exact hq₁.1.trans ((le_div_iff_of_neg hneg).mpr hineq1)
    · exact ((div_le_iff_of_neg hneg).mpr hineq2).trans hq₂.2
  · rw [hzero, mul_zero] at hineq1 hineq2
    have hB0 : hB.eigenvalues₀ i = 0 := le_antisymm hineq1 hineq2
    refine ⟨hSTS.eigenvalues₀ idx_min, le_rfl,
      hSTS.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.zero_le _)), ?_⟩
    rw [hB0, hzero, mul_zero]
  · refine ⟨hB.eigenvalues₀ i / hA.eigenvalues₀ i, ?_, ?_, (div_mul_cancel₀ _ hpos.ne').symm⟩
    · exact hq₂.1.trans ((le_div_iff₀ hpos).mpr hineq2)
    · exact ((div_le_iff₀ hpos).mpr hineq1).trans hq₁.2

/-- Real symmetric specialization of Ostrowski's quantitative law of inertia: for `0 < n`, any
real symmetric matrix `A : Matrix (Fin n) (Fin n) ℝ`, any nonsingular real matrix `S`, and every
index `i`, there exists `θ ∈ [λ_min(SᵀS), λ_max(SᵀS)]` with `λᵢ(Sᵀ A S) = θ * λᵢ(A)`. -/
theorem exists_ostrowski_theta_real {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    (i : Fin (Fintype.card (Fin n))) :
    ∃ θ : ℝ,
      (isHermitian_transpose_mul_self_real S).eigenvalues₀
          ⟨n - 1, by have hc := Fintype.card_fin n; omega⟩ ≤ θ ∧
        θ ≤ (isHermitian_transpose_mul_self_real S).eigenvalues₀
          ⟨0, by have hc := Fintype.card_fin n; omega⟩ ∧
        (by
          have h := Matrix.isHermitian_mul_mul_conjTranspose Sᵀ hA
          simpa using h : (Sᵀ * A * S).IsHermitian).eigenvalues₀ i =
          θ * hA.eigenvalues₀ i := by
  have hAC : (A.map Complex.ofReal).IsHermitian := by
    ext p q
    simp [Complex.conj_ofReal, hA.isSymm.apply p q]
  obtain ⟨θ, hlo, hhi, heq⟩ := exists_ostrowski_theta hn hAC hS i
  have hBR : (Sᵀ * A * S).IsHermitian := by
    have h := Matrix.isHermitian_mul_mul_conjTranspose Sᵀ hA
    simpa using h
  have hBC_eq : (S.map Complex.ofReal)ᵀ * A.map Complex.ofReal * S.map Complex.ofReal =
      (Sᵀ * A * S).map Complex.ofReal := by
    have hmap : ((Sᵀ * A * S).map Complex.ofRealHom) =
        (S.map Complex.ofRealHom)ᵀ * A.map Complex.ofRealHom * S.map Complex.ofRealHom := by
      simp [Matrix.map_mul]
      rfl
    simpa [Complex.ofRealHom] using hmap.symm
  have hBC' : ((Sᵀ * A * S).map Complex.ofReal).IsHermitian := by
    rw [← hBC_eq]
    exact isHermitian_transpose_map_ofReal_mul hAC S
  have heqB : (isHermitian_transpose_map_ofReal_mul hAC S).eigenvalues₀ i =
      hBR.eigenvalues₀ i := by
    have hcongr : (isHermitian_transpose_map_ofReal_mul hAC S).eigenvalues₀ =
        hBC'.eigenvalues₀ := by
      revert hBC'
      rw [← hBC_eq]
      intro hBC'
      rfl
    rw [hcongr, eigenvalues₀_map_ofReal_eq (Sᵀ * A * S) hBR hBC']
  have heqA : hAC.eigenvalues₀ i = hA.eigenvalues₀ i :=
    congrFun (eigenvalues₀_map_ofReal_eq A hA hAC) i
  refine ⟨θ, hlo, hhi, ?_⟩
  rw [← heqB, ← heqA]
  exact heq

/-- **Weyl's additive inequality (lower bound)**: for Hermitian matrices `N, P` of order `n` and
0-based indices `i, j : Fin (Fintype.card (Fin n))` satisfying `n ≤ i + j + 1` (corresponding to
1-based `i' + j' > n` with `k = i + j + 1 - n`), `λᵢ(N) + λⱼ(P) ≤ λ_{i+j+1-n}(N + P)`. -/
theorem weyl_eigenvalues₀_add_lower {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {N P : Matrix (Fin n) (Fin n) 𝕜} (hN : N.IsHermitian) (hP : P.IsHermitian)
    (i j : Fin (Fintype.card (Fin n))) (hij : n ≤ i.val + j.val + 1) :
    hN.eigenvalues₀ i + hP.eigenvalues₀ j ≤
      (hN.add hP).eigenvalues₀
        ⟨i.val + j.val + 1 - n, by
          have _hi := i.isLt
          have _hj := j.isLt
          have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
          omega⟩ := by
  refine hN.le_eigenvalues₀_add hP ?_
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  change (i.val + j.val + 1 - n) + Fintype.card (Fin n) ≤ i.val + j.val + 1
  omega

/-- **Weyl's additive inequality (upper bound)**: for Hermitian matrices `N, P` of order `n` and
0-based indices `i, j : Fin (Fintype.card (Fin n))` satisfying `i + j < n` (corresponding to
1-based `i' + j' - 1 ≤ n` with `k = i + j`), `λ_{i+j}(N + P) ≤ λᵢ(N) + λⱼ(P)`. -/
theorem weyl_eigenvalues₀_add_upper {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {N P : Matrix (Fin n) (Fin n) 𝕜} (hN : N.IsHermitian) (hP : P.IsHermitian)
    (i j : Fin (Fintype.card (Fin n))) (hij : i.val + j.val < n) :
    (hN.add hP).eigenvalues₀
        ⟨i.val + j.val, by
          have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
          omega⟩ ≤
      hN.eigenvalues₀ i + hP.eigenvalues₀ j :=
  hN.eigenvalues₀_add_le hP le_rfl

end OstrowskiAndWeyl


end Papers.arxiv_2204_09872
