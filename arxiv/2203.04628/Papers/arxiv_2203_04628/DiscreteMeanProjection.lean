module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Kassel, Thierry Lévy, "On the mean
   projection theorem for determinantal point processes", arXiv:2203.04628,
   https://arxiv.org/abs/2203.04628, DOI: https://doi.org/10.30757/ALEA.v20-17. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Papers.arxiv_2203_04628.CramerMinor

import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-! # Discrete Mean Projection Theorem for Determinantal Point Processes

Formalization of the discrete mean projection theorem (Theorem 1.1) for a determinantal point
process on $\{0, \dots, d-1\}$ associated with the orthogonal projection onto an $n$-dimensional
subspace $H$ of a $d$-dimensional Euclidean or Hermitian inner product space $E$ over $\mathbb{K}
\in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`):

1. **Projection kernel and discrete DPP probability mass**: for an orthonormal basis
   $(e_0, \dots, e_{d-1})$ of $E$, the projection kernel matrix $K_{ij} = \langle e_i, \Pi^H e_j
   \rangle$ satisfies $K = B^{\mathsf{H}} B$ and $B B^{\mathsf{H}} = I_n$ for the $n \times d$
   frame matrix $B_{ai} = \langle \varphi_a, e_i \rangle$ of any orthonormal basis $(\varphi_a)$
   of $H$. By the Cauchy–Binet formula, $\mathsf{P}(\mathsf{X} = X) = \det(K_{X,X}) =
   |\det(B_X)|^2 \ge 0$ for $|X| = n$ and $\sum_{X \subseteq \{0,\dots,d-1\}} \mathsf{P}(\mathsf{X}
   = X) = 1$.
2. **Almost-sure direct-sum decomposition and oblique projection**: whenever $\mathsf{P}(\mathsf{X}
   = X) > 0$, we have $|X| = n$ and $E = H \oplus E_X^\perp$, where $E_X = \mathrm{span}\{e_x :
   x \in X\}$, defining the oblique projection $\mathsf{P}_X$ onto $H$ parallel to $E_X^\perp$.
3. **Mean minor and exterior power identities**: for every $m \ge 0$ and all index injections
   $I, J : \mathrm{Fin}\, m \hookrightarrow \mathrm{Fin}\, d$,
   $\sum_X \mathsf{P}(\mathsf{X} = X)\det((\mathsf{P}_X)_{I,J}) = \det((\Pi^H)_{I,J})$, and on
   the exterior algebra $\bigwedge E$,
   $\sum_X \mathsf{P}(\mathsf{X} = X) \bigwedge \mathsf{P}_X = \bigwedge \Pi^H$.

## Main declarations

- `coordSubspace`, `projKernelMatrix`, `finsetPrincipalSubmatrix`, `discreteDppProb`,
  `frameMatrix`.
- `frameMatrix_mul_conjTranspose`, `conjTranspose_frameMatrix_mul`, `discreteDppProb_eq_normSq`,
  `discreteDppProb_nonneg`, `sum_discreteDppProb_eq_one`, `exists_discreteDppProb_pos`.
- `discrete_isCompl_of_pos`, `discreteObliqueProj`, `discreteObliqueProj_mem_range`,
  `discreteObliqueProj_apply_of_mem_H`, `discreteObliqueProj_apply_of_mem_orthogonal`,
  `inner_discreteObliqueProj_eq_of_mem`.
- `discrete_mean_projection_minor`, `discrete_mean_exterior_projection`,
  `discrete_mean_exterior_projection_apply`.

## Source correspondence

- `mean-projection-fevrier-2023.tex` (`arXiv:2203.04628`),
  Section 1, Theorem 1.1 (, lines 110–117).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_04628

open scoped InnerProductSpace Matrix

/-! ### Section 1: Coordinate Subspaces, Projection Kernel, and Discrete DPP Measure -/

/-- The coordinate subspace $E_X = \mathrm{span}_{\mathbb{K}}\{e_x : x \in X\} \subseteq E$ spanned
by the orthonormal basis vectors indexed by $X \subseteq \mathrm{Fin}\, d$. -/
noncomputable def coordSubspace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {d : ℕ} (e : OrthonormalBasis (Fin d) 𝕜 E)
    (X : Finset (Fin d)) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (e '' (X : Set (Fin d)))

/-- Unfolding of `coordSubspace`. -/
theorem coordSubspace_def {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {d : ℕ} (e : OrthonormalBasis (Fin d) 𝕜 E) (X : Finset (Fin d)) :
    coordSubspace e X = Submodule.span 𝕜 (e '' (X : Set (Fin d))) :=
  rfl

/-- Each basis vector $e_x$ with $x \in X$ belongs to `coordSubspace e X`. -/
theorem mem_coordSubspace_of_mem {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {d : ℕ} (e : OrthonormalBasis (Fin d) 𝕜 E)
    {X : Finset (Fin d)} {x : Fin d} (hx : x ∈ X) :
    e x ∈ coordSubspace e X :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- A vector $v \in E$ belongs to $(E_X)^\perp$ if and only if $\langle e_x, v \rangle = 0$ for
all $x \in X$. -/
theorem mem_orthogonal_coordSubspace_iff {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {d : ℕ} (e : OrthonormalBasis (Fin d) 𝕜 E)
    (X : Finset (Fin d)) (v : E) :
    v ∈ (coordSubspace e X)ᗮ ↔ ∀ x ∈ X, ⟪e x, v⟫_𝕜 = 0 := by
  rw [coordSubspace_def, Submodule.mem_orthogonal]
  constructor
  · intro hv x hx
    exact hv (e x) (Submodule.subset_span ⟨x, hx, rfl⟩)
  · intro hv u hu
    induction hu using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨x, hx, rfl⟩
      exact hv x hx
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
    | smul c u _ ih => rw [inner_smul_left, ih, mul_zero]

/-- The dimension of the coordinate subspace $E_X$ equals $|X|$. -/
theorem finrank_coordSubspace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {d : ℕ} (e : OrthonormalBasis (Fin d) 𝕜 E) (X : Finset (Fin d)) :
    Module.finrank 𝕜 (coordSubspace e X) = X.card := by
  have hli : LinearIndependent 𝕜 (fun x : X ↦ e x.1) :=
    e.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  have hspan : Submodule.span 𝕜 (Set.range fun x : X ↦ e x.1) = coordSubspace e X := by
    rw [coordSubspace_def]
    congr 1
    ext v
    simp
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe]

/-- The projection kernel matrix $K_{ij} = \langle e_i, \Pi^H e_j \rangle$ associated with an
orthonormal basis $(e_i)_{i \in \mathrm{Fin}\, d}$ of $E$ and a subspace $H \subseteq E$. -/
noncomputable def projKernelMatrix {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E) : Matrix (Fin d) (Fin d) 𝕜 :=
  Matrix.of fun i j : Fin d ↦ ⟪e i, H.starProjection (e j)⟫_𝕜

/-- Entrywise evaluation of `projKernelMatrix`. -/
@[simp]
theorem projKernelMatrix_apply {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E) (i j : Fin d) :
    projKernelMatrix e H i j = ⟪e i, H.starProjection (e j)⟫_𝕜 :=
  rfl

/-- The principal submatrix $K_{X,X}$ of a $d \times d$ matrix $K$ indexed by $X \subseteq
\mathrm{Fin}\, d$. -/
def finsetPrincipalSubmatrix {d : ℕ} {R : Type*}
    (K : Matrix (Fin d) (Fin d) R) (X : Finset (Fin d)) : Matrix X X R :=
  K.submatrix (fun x : X ↦ (x : Fin d)) (fun x : X ↦ (x : Fin d))

/-- Entrywise evaluation of `finsetPrincipalSubmatrix`. -/
@[simp]
theorem finsetPrincipalSubmatrix_apply {d : ℕ} {R : Type*}
    (K : Matrix (Fin d) (Fin d) R) (X : Finset (Fin d)) (x y : X) :
    finsetPrincipalSubmatrix K X x y = K x.1 y.1 :=
  rfl

/-- Determinant equality between `finsetPrincipalSubmatrix K X` and the ordered minor
`K.submatrix (X.orderEmbOfFin hX) (X.orderEmbOfFin hX)`. -/
theorem det_finsetPrincipalSubmatrix_eq {d n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin d) (Fin d) R) (X : Finset (Fin d)) (hX : X.card = n) :
    (finsetPrincipalSubmatrix K X).det =
      (K.submatrix (X.orderEmbOfFin hX) (X.orderEmbOfFin hX)).det := by
  let σ : Fin n ≃ X := (Finset.orderIsoOfFin X hX).toEquiv
  have hsub : (finsetPrincipalSubmatrix K X).submatrix σ σ =
      K.submatrix (X.orderEmbOfFin hX) (X.orderEmbOfFin hX) := by
    ext a b
    rfl
  rw [← hsub, Matrix.det_submatrix_equiv_self]

/-- The discrete projection-kernel determinantal point process probability mass
$\mathsf{P}(\mathsf{X} = X) = \mathbf{1}_{|X| = \dim H}\,\mathrm{Re}\det(K_{X,X})$. -/
noncomputable def discreteDppProb {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E) (X : Finset (Fin d)) : ℝ :=
  if X.card = Module.finrank 𝕜 H then
    RCLike.re (finsetPrincipalSubmatrix (projKernelMatrix e H) X).det
  else 0

/-- Evaluation of `discreteDppProb` when $|X| = \dim H$. -/
theorem discreteDppProb_of_card_eq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E) {X : Finset (Fin d)}
    (hX : X.card = Module.finrank 𝕜 H) :
    discreteDppProb e H X = RCLike.re (finsetPrincipalSubmatrix (projKernelMatrix e H) X).det := by
  simp [discreteDppProb, hX]

/-- Vanishing of `discreteDppProb` when $|X| \neq \dim H$. -/
theorem discreteDppProb_of_card_ne {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E) {X : Finset (Fin d)}
    (hX : X.card ≠ Module.finrank 𝕜 H) :
    discreteDppProb e H X = 0 := by
  simp [discreteDppProb, hX]

/-! ### Section 2: Frame Matrix Factorization and Cauchy–Binet Normalization -/

/-- The $n \times d$ frame matrix $B_{ai} = \langle \varphi_a, e_i \rangle$ of an orthonormal
basis $(\varphi_a)_{a \in \mathrm{Fin}\, n}$ of $H$ with respect to
$(e_i)_{i \in \mathrm{Fin}\, d}$. -/
noncomputable def frameMatrix {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E)
    (φ : OrthonormalBasis (Fin (Module.finrank 𝕜 H)) 𝕜 H) :
    Matrix (Fin (Module.finrank 𝕜 H)) (Fin d) 𝕜 :=
  Matrix.of fun a i ↦ ⟪(φ a : E), e i⟫_𝕜

/-- Entrywise evaluation of `frameMatrix`. -/
@[simp]
theorem frameMatrix_apply {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E)
    (φ : OrthonormalBasis (Fin (Module.finrank 𝕜 H)) 𝕜 H)
    (a : Fin (Module.finrank 𝕜 H)) (i : Fin d) :
    frameMatrix e H φ a i = ⟪(φ a : E), e i⟫_𝕜 :=
  rfl

/-- Orthonormality of $(\varphi_a)$ gives $B B^{\mathsf{H}} = I_n$. -/
theorem frameMatrix_mul_conjTranspose {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E)
    (φ : OrthonormalBasis (Fin (Module.finrank 𝕜 H)) 𝕜 H) :
    frameMatrix e H φ * (frameMatrix e H φ)ᴴ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, frameMatrix_apply, RCLike.star_def,
    inner_conj_symm, Matrix.one_apply]
  rw [e.sum_inner_mul_inner (φ a : E) (φ b : E)]
  exact orthonormal_iff_ite.mp φ.orthonormal a b

/-- Orthogonal projection expansion gives $B^{\mathsf{H}} B = K$. -/
theorem conjTranspose_frameMatrix_mul {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E)
    (φ : OrthonormalBasis (Fin (Module.finrank 𝕜 H)) 𝕜 H) :
    (frameMatrix e H φ)ᴴ * frameMatrix e H φ = projKernelMatrix e H := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, frameMatrix_apply,
    projKernelMatrix_apply, RCLike.star_def, inner_conj_symm]
  have hproj : H.starProjection (e j) = ∑ a, ⟪(φ a : E), e j⟫_𝕜 • (φ a : E) := by
    rw [Submodule.starProjection_apply]
    have hsum := congrArg Subtype.val (φ.sum_repr (H.orthogonalProjectionOnto (e j))).symm
    simpa [OrthonormalBasis.repr_apply_apply] using hsum
  rw [hproj, inner_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_smul_right, mul_comm]

/-- For $|X| = \dim H$, the discrete DPP probability mass equals the squared modulus of the
maximal minor $|\det(B_X)|^2$. -/
theorem discreteDppProb_eq_normSq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E)
    (φ : OrthonormalBasis (Fin (Module.finrank 𝕜 H)) 𝕜 H)
    {X : Finset (Fin d)} (hX : X.card = Module.finrank 𝕜 H) :
    discreteDppProb e H X =
      ‖(colSubmatrix (frameMatrix e H φ) (X.orderEmbOfFin hX).toEmbedding).det‖ ^ 2 := by
  let B := frameMatrix e H φ
  let I : Fin (Module.finrank 𝕜 H) ↪ Fin d := (X.orderEmbOfFin hX).toEmbedding
  have hsub : (projKernelMatrix e H).submatrix (X.orderEmbOfFin hX) (X.orderEmbOfFin hX) =
      (colSubmatrix B I)ᴴ * colSubmatrix B I := by
    ext a b
    rw [← conjTranspose_frameMatrix_mul e H φ]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, colSubmatrix_apply, I, B]
  have hdet : (finsetPrincipalSubmatrix (projKernelMatrix e H) X).det =
      ((‖(colSubmatrix B I).det‖ ^ 2 : ℝ) : 𝕜) := by
    rw [det_finsetPrincipalSubmatrix_eq _ X hX, hsub, Matrix.det_mul,
      Matrix.det_conjTranspose, mul_comm, RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
  rw [discreteDppProb_of_card_eq e H hX, hdet, RCLike.ofReal_re]

/-- Every discrete DPP probability weight $\mathsf{P}(\mathsf{X} = X)$ is nonnegative. -/
theorem discreteDppProb_nonneg {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E) (X : Finset (Fin d)) :
    0 ≤ discreteDppProb e H X := by
  by_cases hX : X.card = Module.finrank 𝕜 H
  · rw [discreteDppProb_eq_normSq e H (stdOrthonormalBasis 𝕜 H) hX]
    exact sq_nonneg _
  · rw [discreteDppProb_of_card_ne e H hX]

private lemma plucker_frameMatrix_eq_det_colSubmatrix {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E)
    (φ : OrthonormalBasis (Fin (Module.finrank 𝕜 H)) 𝕜 H)
    (s : Set.powersetCard (Fin d) (Module.finrank 𝕜 H)) :
    TauCeti.plucker (frameMatrix e H φ).row s =
      (colSubmatrix (frameMatrix e H φ)
        (s.1.orderEmbOfFin (Set.powersetCard.card_eq s)).toEmbedding).det := by
  rw [TauCeti.plucker_apply]
  congr 1

/-- Total probability normalization $\sum_{X \subseteq \mathrm{Fin}\, d} \mathsf{P}(\mathsf{X} = X)
= 1$, proved via the Hermitian Cauchy–Binet formula applied to $B B^{\mathsf{H}} = I_n$. -/
theorem sum_discreteDppProb_eq_one {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E) :
    ∑ X : Finset (Fin d), discreteDppProb e H X = 1 := by
  let n := Module.finrank 𝕜 H
  let φ := stdOrthonormalBasis 𝕜 H
  let B := frameMatrix e H φ
  have hcb : (1 : 𝕜) = ∑ s : Set.powersetCard (Fin d) n,
      TauCeti.plucker B.row s * star (TauCeti.plucker B.row s) := by
    have h1 : (B * Bᴴ).det = 1 := by
      rw [frameMatrix_mul_conjTranspose e H φ, Matrix.det_one]
    rw [← h1]
    exact TauCeti.det_mul_conjTranspose_eq_sum_plucker_mul_star B.row
  have hre : (1 : ℝ) = ∑ s : Set.powersetCard (Fin d) n, discreteDppProb e H s.1 := by
    have h1 := congrArg RCLike.re hcb
    rw [RCLike.one_re, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [plucker_frameMatrix_eq_det_colSubmatrix e H φ s,
      discreteDppProb_eq_normSq e H φ (Set.powersetCard.card_eq s),
      RCLike.star_def, RCLike.mul_conj]
    simp
  suffices hsum : ∑ X : Finset (Fin d), discreteDppProb e H X =
      ∑ s : Set.powersetCard (Fin d) n, discreteDppProb e H s.1 from hsum.trans hre.symm
  have hfilter : ∑ X : Finset (Fin d), discreteDppProb e H X =
      ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin d) ↦ X.card = n), discreteDppProb e H X := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun X : Finset (Fin d) ↦ X.card = n)]
    have hzero : ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin d) ↦ ¬X.card = n),
        discreteDppProb e H X = 0 := by
      refine Finset.sum_eq_zero fun X hX ↦ ?_
      exact discreteDppProb_of_card_ne e H (Finset.mem_filter.mp hX).2
    rw [hzero, add_zero]
  rw [hfilter]
  refine (Finset.sum_bij (fun (s : Set.powersetCard (Fin d) n) _ ↦ s.1)
    (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.powersetCard.card_eq s⟩)
    (fun s₁ _ s₂ _ h ↦ Subtype.ext h)
    (fun X hX ↦ ⟨Set.powersetCard.ofCard (Finset.mem_filter.mp hX).2, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- Non-vacuity of the discrete DPP support: for every subspace $H$, there exists at least one
subset $X \subseteq \mathrm{Fin}\, d$ with strictly positive DPP probability mass. -/
theorem exists_discreteDppProb_pos {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E) :
    ∃ X : Finset (Fin d), 0 < discreteDppProb e H X := by
  by_contra hall
  push Not at hall
  have hzero : ∀ X : Finset (Fin d), discreteDppProb e H X = 0 := fun X ↦
    le_antisymm (hall X) (discreteDppProb_nonneg e H X)
  have hsum := sum_discreteDppProb_eq_one e H
  simp [hzero] at hsum

/-! ### Section 3: Direct-Sum Decomposition and Oblique Projection -/

/-- Whenever $\mathsf{P}(\mathsf{X} = X) > 0$, we have $|X| = \dim H$ and the direct-sum
decomposition $E = H \oplus E_X^\perp$ holds (`Theorem 1.1`, first assertion). -/
theorem discrete_isCompl_of_pos {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E) {X : Finset (Fin d)}
    (hpos : 0 < discreteDppProb e H X) :
    X.card = Module.finrank 𝕜 H ∧ IsCompl H (coordSubspace e X)ᗮ := by
  have hX : X.card = Module.finrank 𝕜 H := by
    by_contra hne
    rw [discreteDppProb_of_card_ne e H hne] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hX, ?_⟩
  let φ := stdOrthonormalBasis 𝕜 H
  let B := frameMatrix e H φ
  let I : Fin (Module.finrank 𝕜 H) ↪ Fin d := (X.orderEmbOfFin hX).toEmbedding
  have hdet_ne : (colSubmatrix B I).det ≠ 0 := by
    intro h0
    rw [discreteDppProb_eq_normSq e H φ hX, h0] at hpos
    simp at hpos
  have hdet_conj_ne : ((colSubmatrix B I)ᴴ).det ≠ 0 := by
    rw [Matrix.det_conjTranspose]
    exact star_ne_zero.mpr hdet_ne
  have hdisj : Disjoint H (coordSubspace e X)ᗮ := by
    rw [Submodule.disjoint_def]
    intro v hvH hvOrtho
    let c : Fin (Module.finrank 𝕜 H) → 𝕜 := fun b ↦ (φ.repr ⟨v, hvH⟩).ofLp b
    have hv_eq : v = ∑ b, c b • (φ b : E) := by
      have hsum := congrArg Subtype.val (φ.sum_repr ⟨v, hvH⟩).symm
      simpa [c] using hsum
    have hmul : ((colSubmatrix B I)ᴴ).mulVec c = 0 := by
      ext a
      have ha_mem : I a ∈ X := Finset.orderEmbOfFin_mem X hX a
      have hinner0 : ⟪e (I a), v⟫_𝕜 = 0 :=
        (mem_orthogonal_coordSubspace_iff e X v).mp hvOrtho (I a) ha_mem
      rw [hv_eq, inner_sum] at hinner0
      simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, colSubmatrix_apply, B, I,
        RCLike.star_def, inner_conj_symm, inner_smul_right, mul_comm] using hinner0
    have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_conj_ne hmul
    rw [hv_eq, hc0]
    simp
  have hdim_sum : Module.finrank 𝕜 H + Module.finrank 𝕜 (coordSubspace e X)ᗮ =
      Module.finrank 𝕜 E := by
    rw [← hX, ← finrank_coordSubspace e X]
    exact Submodule.finrank_add_finrank_orthogonal (coordSubspace e X)
  have hsup_dim : Module.finrank 𝕜 (H ⊔ (coordSubspace e X)ᗮ : Submodule 𝕜 E) =
      Module.finrank 𝕜 E := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq H (coordSubspace e X)ᗮ
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h
    exact h.trans hdim_sum
  exact ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq hsup_dim)⟩

/-- The oblique projection $\mathsf{P}_X : E \to E$ onto $H$ parallel to $E_X^\perp$ when
$E = H \oplus E_X^\perp$, and $0$ otherwise. -/
noncomputable def discreteObliqueProj {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {d : ℕ} (e : OrthonormalBasis (Fin d) 𝕜 E)
    (H : Submodule 𝕜 E) (X : Finset (Fin d)) : E →ₗ[𝕜] E := by
  classical
  exact if hX : IsCompl H (coordSubspace e X)ᗮ then
    H.subtype.comp (LinearMap.linearProjOfIsCompl (coordSubspace e X)ᗮ H.subtype
      H.injective_subtype (by rwa [Submodule.range_subtype]))
  else 0

/-- The image of `discreteObliqueProj e H X` always lies in $H$. -/
theorem discreteObliqueProj_mem_range {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {d : ℕ} (e : OrthonormalBasis (Fin d) 𝕜 E)
    (H : Submodule 𝕜 E) (X : Finset (Fin d)) (v : E) :
    discreteObliqueProj e H X v ∈ H := by
  classical
  by_cases hX : IsCompl H (coordSubspace e X)ᗮ
  · simp [discreteObliqueProj, hX]
  · simp [discreteObliqueProj, hX]

/-- When $E = H \oplus E_X^\perp$, `discreteObliqueProj e H X` acts as the identity on $H$. -/
theorem discreteObliqueProj_apply_of_mem_H {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {d : ℕ} (e : OrthonormalBasis (Fin d) 𝕜 E)
    (H : Submodule 𝕜 E) {X : Finset (Fin d)} (hX : IsCompl H (coordSubspace e X)ᗮ)
    {v : E} (hv : v ∈ H) :
    discreteObliqueProj e H X v = v := by
  classical
  simp only [discreteObliqueProj, hX, ↓reduceDIte, LinearMap.comp_apply, Submodule.coe_subtype]
  have hcompl : IsCompl (LinearMap.range H.subtype) (coordSubspace e X)ᗮ := by
    rwa [Submodule.range_subtype]
  exact congrArg Subtype.val
    (LinearMap.linearProjOfIsCompl_apply_left (q := (coordSubspace e X)ᗮ) (i := H.subtype)
      H.injective_subtype hcompl (⟨v, hv⟩ : H))

/-- `discreteObliqueProj e H X` vanishes on $E_X^\perp$. -/
theorem discreteObliqueProj_apply_of_mem_orthogonal {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {d : ℕ} (e : OrthonormalBasis (Fin d) 𝕜 E)
    (H : Submodule 𝕜 E) (X : Finset (Fin d)) {w : E} (hw : w ∈ (coordSubspace e X)ᗮ) :
    discreteObliqueProj e H X w = 0 := by
  classical
  by_cases hX : IsCompl H (coordSubspace e X)ᗮ
  · simp only [discreteObliqueProj, hX, ↓reduceDIte, LinearMap.comp_apply]
    have hcompl : IsCompl (LinearMap.range H.subtype) (coordSubspace e X)ᗮ := by
      rwa [Submodule.range_subtype]
    rw [LinearMap.linearProjOfIsCompl_apply_right' (q := (coordSubspace e X)ᗮ) (i := H.subtype)
      H.injective_subtype hcompl w hw, map_zero]
  · simp [discreteObliqueProj, hX]

/-- When $E = H \oplus E_X^\perp$, the residual $v - \mathsf{P}_X v$ belongs to $E_X^\perp$. -/
theorem sub_discreteObliqueProj_mem_orthogonal {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {d : ℕ} (e : OrthonormalBasis (Fin d) 𝕜 E)
    (H : Submodule 𝕜 E) {X : Finset (Fin d)} (hX : IsCompl H (coordSubspace e X)ᗮ) (v : E) :
    v - discreteObliqueProj e H X v ∈ (coordSubspace e X)ᗮ := by
  classical
  have hcompl : IsCompl (LinearMap.range H.subtype) (coordSubspace e X)ᗮ := by
    rwa [Submodule.range_subtype]
  have hker : LinearMap.ker (LinearMap.linearProjOfIsCompl (coordSubspace e X)ᗮ H.subtype
      H.injective_subtype hcompl) = (coordSubspace e X)ᗮ :=
    LinearMap.ker_linearProjOfIsCompl (coordSubspace e X)ᗮ H.subtype H.injective_subtype hcompl
  rw [← hker, LinearMap.mem_ker, map_sub]
  have hleft := LinearMap.linearProjOfIsCompl_apply_left (q := (coordSubspace e X)ᗮ)
    (i := H.subtype) H.injective_subtype hcompl
    (⟨discreteObliqueProj e H X v, discreteObliqueProj_mem_range e H X v⟩ : H)
  have hsub : H.subtype (⟨discreteObliqueProj e H X v,
      discreteObliqueProj_mem_range e H X v⟩ : H) = discreteObliqueProj e H X v := rfl
  rw [hsub] at hleft
  rw [hleft]
  simp [discreteObliqueProj, hX]

/-- Interpolation property of $\mathsf{P}_X$: for every $x \in X$ and $v \in E$,
$\langle e_x, \mathsf{P}_X v \rangle = \langle e_x, v \rangle$. -/
theorem inner_discreteObliqueProj_eq_of_mem {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {d : ℕ} (e : OrthonormalBasis (Fin d) 𝕜 E)
    (H : Submodule 𝕜 E) {X : Finset (Fin d)} (hX : IsCompl H (coordSubspace e X)ᗮ)
    {x : Fin d} (hx : x ∈ X) (v : E) :
    ⟪e x, discreteObliqueProj e H X v⟫_𝕜 = ⟪e x, v⟫_𝕜 := by
  have hres := (mem_orthogonal_coordSubspace_iff e X _).mp
    (sub_discreteObliqueProj_mem_orthogonal e H hX v) x hx
  rw [inner_sub_right, sub_eq_zero] at hres
  exact hres.symm

/-! ### Section 4: Mean Minor and Exterior Power Identities (`Theorem 1.1`) -/

private lemma toMatrix_orthonormalBasis_apply {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {d : ℕ} (e : OrthonormalBasis (Fin d) 𝕜 E)
    (f : E →ₗ[𝕜] E) (i j : Fin d) :
    LinearMap.toMatrix e.toBasis e.toBasis f i j = ⟪e i, f (e j)⟫_𝕜 := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

private lemma obliqueProj_minor_eq_cauchyBinet {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {d m : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E)
    (φ : OrthonormalBasis (Fin (Module.finrank 𝕜 H)) 𝕜 H)
    (I J : Fin m ↪ Fin d) (X : Finset (Fin d)) :
    ((LinearMap.toMatrix e.toBasis e.toBasis (discreteObliqueProj e H X)).submatrix I J).det =
      ∑ S : Set.powersetCard (Fin (Module.finrank 𝕜 H)) m,
        star (Matrix.of fun k l : Fin m ↦
          frameMatrix e H φ (S.1.orderEmbOfFin (Set.powersetCard.card_eq S) k) (I l)).det *
        (rowSubmatrix (Matrix.of fun (b : Fin (Module.finrank 𝕜 H)) (l : Fin m) ↦
          ⟪(φ b : E), discreteObliqueProj e H X (e (J l))⟫_𝕜)
          (S.1.orderEmbOfFin (Set.powersetCard.card_eq S)).toEmbedding).det := by
  let n := Module.finrank 𝕜 H
  let B := frameMatrix e H φ
  let BI : Matrix (Fin n) (Fin m) 𝕜 := B.submatrix id I
  let A : Matrix (Fin n) (Fin m) 𝕜 :=
    Matrix.of fun (b : Fin n) (l : Fin m) ↦ ⟪(φ b : E), discreteObliqueProj e H X (e (J l))⟫_𝕜
  have hmat : (LinearMap.toMatrix e.toBasis e.toBasis (discreteObliqueProj e H X)).submatrix I J =
      BIᴴ * A := by
    ext k l
    simp only [Matrix.submatrix_apply, toMatrix_orthonormalBasis_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, id_eq, BI, B, A, frameMatrix_apply, RCLike.star_def,
      inner_conj_symm, Matrix.of_apply]
    have hexp : discreteObliqueProj e H X (e (J l)) =
        ∑ b : Fin n, ⟪(φ b : E), discreteObliqueProj e H X (e (J l))⟫_𝕜 • (φ b : E) := by
      let u : H := ⟨discreteObliqueProj e H X (e (J l)),
        discreteObliqueProj_mem_range e H X (e (J l))⟩
      have hsum := congrArg Subtype.val (φ.sum_repr u).symm
      simpa [OrthonormalBasis.repr_apply_apply] using hsum
    conv_lhs => rw [hexp, inner_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inner_smul_right, mul_comm]
  rw [hmat]
  have hcb := TauCeti.det_mul_transpose_eq_sum_plucker_mul BIᴴ.row Aᵀ.row
  have hprod : Matrix.of BIᴴ.row * (Matrix.of Aᵀ.row).transpose = BIᴴ * A := by
    ext k l
    simp [Matrix.mul_apply]
  rw [← hprod, hcb]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  · rw [TauCeti.plucker_apply, ← Matrix.det_conjTranspose]
    congr 1
  · rw [TauCeti.plucker_apply, ← Matrix.det_transpose]
    congr 1

private noncomputable def frameReplCols {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {d m : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E)
    (φ : OrthonormalBasis (Fin (Module.finrank 𝕜 H)) 𝕜 H)
    (J : Fin m ↪ Fin d) (L : Fin m ↪ Fin (Module.finrank 𝕜 H)) :
    Matrix (Fin d) (Fin (Module.finrank 𝕜 H)) 𝕜 := by
  classical
  exact Matrix.of fun (i : Fin d) (b : Fin (Module.finrank 𝕜 H)) ↦
    if h : b ∈ Set.range L then ⟪e i, e (J (Classical.choose h))⟫_𝕜
    else (frameMatrix e H φ)ᴴ i b

private lemma prob_mul_obliqueProj_minor_eq_cramer {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d m : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E)
    (φ : OrthonormalBasis (Fin (Module.finrank 𝕜 H)) 𝕜 H)
    (J : Fin m ↪ Fin d) {X : Finset (Fin d)} (hX : X.card = Module.finrank 𝕜 H)
    (L : Fin m ↪ Fin (Module.finrank 𝕜 H)) :
    (discreteDppProb e H X : 𝕜) *
        (rowSubmatrix (Matrix.of fun (b : Fin (Module.finrank 𝕜 H)) (l : Fin m) ↦
          ⟪(φ b : E), discreteObliqueProj e H X (e (J l))⟫_𝕜) L).det =
      (colSubmatrix (frameMatrix e H φ) (X.orderEmbOfFin hX).toEmbedding).det *
        (rowSubmatrix (frameReplCols e H φ J L) (X.orderEmbOfFin hX).toEmbedding).det := by
  classical
  let n := Module.finrank 𝕜 H
  let B := frameMatrix e H φ
  let KX : Fin n ↪ Fin d := (X.orderEmbOfFin hX).toEmbedding
  let MX : Matrix (Fin n) (Fin n) 𝕜 := (colSubmatrix B KX)ᴴ
  let AX : Matrix (Fin n) (Fin m) 𝕜 :=
    Matrix.of fun (b : Fin n) (l : Fin m) ↦ ⟪(φ b : E), discreteObliqueProj e H X (e (J l))⟫_𝕜
  let FX : Matrix (Fin n) (Fin m) 𝕜 := Matrix.of fun (a : Fin n) (l : Fin m) ↦ ⟪e (KX a), e (J l)⟫_𝕜
  have hrep : replaceCols MX L FX = rowSubmatrix (frameReplCols e H φ J L) KX := by
    ext a b
    by_cases hb : b ∈ Set.range L
    · rcases hb with ⟨k, rfl⟩
      have hk : L k ∈ Set.range L := ⟨k, rfl⟩
      simp only [replaceCols_apply_range, FX, Matrix.of_apply, rowSubmatrix_apply, frameReplCols,
        hk, ↓reduceDIte]
      exact congrArg (fun r : Fin m ↦ ⟪e (KX a), e (J r)⟫_𝕜)
        (L.injective (Classical.choose_spec hk)).symm
    · simp only [replaceCols_apply_not_mem_range _ _ _ _ _ hb, MX, Matrix.conjTranspose_apply,
        colSubmatrix_apply, rowSubmatrix_apply, frameReplCols, Matrix.of_apply, hb, ↓reduceDIte]
      rfl
  have hprob_eq : (discreteDppProb e H X : 𝕜) =
      (colSubmatrix B KX).det * star (colSubmatrix B KX).det := by
    rw [discreteDppProb_eq_normSq e H φ hX, RCLike.ofReal_pow, RCLike.star_def, RCLike.mul_conj]
  rw [← hrep, hprob_eq]
  by_cases hdet0 : (colSubmatrix B KX).det = 0
  · change (colSubmatrix B KX).det * star (colSubmatrix B KX).det * _ =
      (colSubmatrix B KX).det * _
    rw [hdet0]
    simp
  · have hpos : 0 < discreteDppProb e H X := by
      rw [discreteDppProb_eq_normSq e H φ hX]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdet0)
    have hcompl : IsCompl H (coordSubspace e X)ᗮ := (discrete_isCompl_of_pos e H hpos).2
    have hMA : MX * AX = FX := by
      ext a l
      simp only [Matrix.mul_apply, MX, Matrix.conjTranspose_apply, colSubmatrix_apply, B,
        frameMatrix_apply, RCLike.star_def, inner_conj_symm, AX, Matrix.of_apply, FX]
      have hexp : discreteObliqueProj e H X (e (J l)) =
          ∑ b : Fin n, ⟪(φ b : E), discreteObliqueProj e H X (e (J l))⟫_𝕜 • (φ b : E) := by
        let u : H := ⟨discreteObliqueProj e H X (e (J l)),
          discreteObliqueProj_mem_range e H X (e (J l))⟩
        have hsum := congrArg Subtype.val (φ.sum_repr u).symm
        simpa [OrthonormalBasis.repr_apply_apply] using hsum
      have hinterp : ⟪e (KX a), discreteObliqueProj e H X (e (J l))⟫_𝕜 = ⟪e (KX a), e (J l)⟫_𝕜 :=
        inner_discreteObliqueProj_eq_of_mem e H hcompl
          (Finset.orderEmbOfFin_mem X hX a) (e (J l))
      rw [← hinterp]
      conv_rhs => rw [hexp, inner_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [inner_smul_right, mul_comm]
    have hcramer := det_mul_rowSubmatrix_eq_det_replaceCols MX L AX FX hMA
    have hMX_det : star (colSubmatrix B KX).det = MX.det :=
      (Matrix.det_conjTranspose (colSubmatrix B KX)).symm
    rw [hMX_det, mul_assoc, hcramer]

private lemma sum_subset_cramer_minor_eq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d m : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E)
    (φ : OrthonormalBasis (Fin (Module.finrank 𝕜 H)) 𝕜 H)
    (J : Fin m ↪ Fin d) (L : Fin m ↪ Fin (Module.finrank 𝕜 H)) :
    ∑ X : Finset (Fin d), (discreteDppProb e H X : 𝕜) *
        (rowSubmatrix (Matrix.of fun (b : Fin (Module.finrank 𝕜 H)) (l : Fin m) ↦
          ⟪(φ b : E), discreteObliqueProj e H X (e (J l))⟫_𝕜) L).det =
      (Matrix.of fun k l : Fin m ↦ frameMatrix e H φ (L k) (J l)).det := by
  classical
  let n := Module.finrank 𝕜 H
  let B := frameMatrix e H φ
  let CS : Matrix (Fin d) (Fin n) 𝕜 := frameReplCols e H φ J L
  have hfilter : ∑ X : Finset (Fin d), (discreteDppProb e H X : 𝕜) *
      (rowSubmatrix (Matrix.of fun (b : Fin n) (l : Fin m) ↦
        ⟪(φ b : E), discreteObliqueProj e H X (e (J l))⟫_𝕜) L).det =
      ∑ s : Set.powersetCard (Fin d) n,
        TauCeti.plucker B.row s * TauCeti.plucker CSᵀ.row s := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun X : Finset (Fin d) ↦ X.card = n)]
    have hzero : ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin d) ↦ ¬X.card = n),
        (discreteDppProb e H X : 𝕜) *
          (rowSubmatrix (Matrix.of fun (b : Fin n) (l : Fin m) ↦
            ⟪(φ b : E), discreteObliqueProj e H X (e (J l))⟫_𝕜) L).det = 0 := by
      refine Finset.sum_eq_zero fun X hX ↦ ?_
      rw [discreteDppProb_of_card_ne e H (Finset.mem_filter.mp hX).2]
      simp
    rw [hzero, add_zero]
    refine Finset.sum_bij
      (fun X hX ↦ Set.powersetCard.ofCard (Finset.mem_filter.mp hX).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun X₁ _ X₂ _ h ↦ congrArg Subtype.val h)
      (fun s _ ↦ ⟨s.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Set.powersetCard.card_eq s⟩, rfl⟩)
      (fun X hX ↦ ?_)
    have hcard : X.card = n := (Finset.mem_filter.mp hX).2
    let s : Set.powersetCard (Fin d) n := Set.powersetCard.ofCard hcard
    rw [prob_mul_obliqueProj_minor_eq_cramer e H φ J hcard L,
      plucker_frameMatrix_eq_det_colSubmatrix e H φ s]
    congr 1
    rw [TauCeti.plucker_apply, ← Matrix.det_transpose]
    congr 1
  have hprod : Matrix.of B.row * (Matrix.of CSᵀ.row).transpose =
      replaceCols (1 : Matrix (Fin n) (Fin n) 𝕜) L (B.submatrix id J) := by
    ext a b
    by_cases hb : b ∈ Set.range L
    · rcases hb with ⟨k, rfl⟩
      have hk : L k ∈ Set.range L := ⟨k, rfl⟩
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.row_apply, Matrix.transpose_apply, CS,
        frameReplCols, hk, ↓reduceDIte, replaceCols_apply_range, Matrix.submatrix_apply, id_eq, B,
        frameMatrix_apply]
      have hidx : Classical.choose hk = k := L.injective (Classical.choose_spec hk)
      rw [hidx]
      have hsum := e.sum_inner_mul_inner (φ a : E) (e (J k))
      simpa [inner_conj_symm] using hsum
    · simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.row_apply, Matrix.transpose_apply, CS,
        frameReplCols, hb, ↓reduceDIte, Matrix.conjTranspose_apply,
        replaceCols_apply_not_mem_range _ _ _ _ _ hb, Matrix.one_apply]
      have hBB := congrFun (congrFun (frameMatrix_mul_conjTranspose e H φ) a) b
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, B, Matrix.one_apply] using hBB
  rw [hfilter, ← TauCeti.det_mul_transpose_eq_sum_plucker_mul, hprod, det_replaceCols_one]
  rfl

/-- **Discrete mean minor theorem (`Theorem 1.1`)**: for every $m \ge 0$ and all index injections
$I, J : \mathrm{Fin}\, m \hookrightarrow \mathrm{Fin}\, d$, the expected $(I, J)$-minor of the
random oblique projection $\mathsf{P}_{\mathsf{X}}$ equals the $(I, J)$-minor of the orthogonal
projection $\Pi^H$ in the orthonormal basis $e$. -/
theorem discrete_mean_projection_minor {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E) (m : ℕ) (I J : Fin m ↪ Fin d) :
    ∑ X : Finset (Fin d), (discreteDppProb e H X : 𝕜) *
        ((LinearMap.toMatrix e.toBasis e.toBasis (discreteObliqueProj e H X)).submatrix I J).det =
      ((LinearMap.toMatrix e.toBasis e.toBasis
        H.starProjection.toLinearMap).submatrix I J).det := by
  let n := Module.finrank 𝕜 H
  let φ := stdOrthonormalBasis 𝕜 H
  let B := frameMatrix e H φ
  let BI : Matrix (Fin n) (Fin m) 𝕜 := B.submatrix id I
  let BJ : Matrix (Fin n) (Fin m) 𝕜 := B.submatrix id J
  simp_rw [obliqueProj_minor_eq_cauchyBinet e H φ I J, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner_sum : ∀ S : Set.powersetCard (Fin n) m,
      ∑ X : Finset (Fin d), (discreteDppProb e H X : 𝕜) *
        (star (Matrix.of fun k l : Fin m ↦
          frameMatrix e H φ (S.1.orderEmbOfFin (Set.powersetCard.card_eq S) k) (I l)).det *
        (rowSubmatrix (Matrix.of fun (b : Fin n) (l : Fin m) ↦
          ⟪(φ b : E), discreteObliqueProj e H X (e (J l))⟫_𝕜)
          (S.1.orderEmbOfFin (Set.powersetCard.card_eq S)).toEmbedding).det) =
      star (Matrix.of fun k l : Fin m ↦
          frameMatrix e H φ (S.1.orderEmbOfFin (Set.powersetCard.card_eq S) k) (I l)).det *
        (Matrix.of fun k l : Fin m ↦
          frameMatrix e H φ (S.1.orderEmbOfFin (Set.powersetCard.card_eq S) k) (J l)).det := by
    intro S
    have hmul : ∀ X : Finset (Fin d), (discreteDppProb e H X : 𝕜) *
        (star (Matrix.of fun k l : Fin m ↦
          frameMatrix e H φ (S.1.orderEmbOfFin (Set.powersetCard.card_eq S) k) (I l)).det *
        (rowSubmatrix (Matrix.of fun (b : Fin n) (l : Fin m) ↦
          ⟪(φ b : E), discreteObliqueProj e H X (e (J l))⟫_𝕜)
          (S.1.orderEmbOfFin (Set.powersetCard.card_eq S)).toEmbedding).det) =
        star (Matrix.of fun k l : Fin m ↦
          frameMatrix e H φ (S.1.orderEmbOfFin (Set.powersetCard.card_eq S) k) (I l)).det *
          ((discreteDppProb e H X : 𝕜) *
          (rowSubmatrix (Matrix.of fun (b : Fin n) (l : Fin m) ↦
            ⟪(φ b : E), discreteObliqueProj e H X (e (J l))⟫_𝕜)
            (S.1.orderEmbOfFin (Set.powersetCard.card_eq S)).toEmbedding).det) := fun _ ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum]
    rw [sum_subset_cramer_minor_eq e H φ J
      (S.1.orderEmbOfFin (Set.powersetCard.card_eq S)).toEmbedding]
    rfl
  rw [Finset.sum_congr rfl fun S _ ↦ hinner_sum S]
  have hcb := TauCeti.det_mul_transpose_eq_sum_plucker_mul BIᴴ.row BJᵀ.row
  have hterms : ∑ S : Set.powersetCard (Fin n) m,
      TauCeti.plucker BIᴴ.row S * TauCeti.plucker BJᵀ.row S =
      ∑ S : Set.powersetCard (Fin n) m,
        star (Matrix.of fun k l : Fin m ↦
          frameMatrix e H φ (S.1.orderEmbOfFin (Set.powersetCard.card_eq S) k) (I l)).det *
          (Matrix.of fun k l : Fin m ↦
            frameMatrix e H φ (S.1.orderEmbOfFin (Set.powersetCard.card_eq S) k) (J l)).det := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1
    · rw [TauCeti.plucker_apply, ← Matrix.det_conjTranspose]
      congr 1
    · rw [TauCeti.plucker_apply, ← Matrix.det_transpose]
      congr 1
  rw [← hterms, ← hcb]
  congr 1
  ext k l
  have hBB := congrFun (congrFun (conjTranspose_frameMatrix_mul e H φ) (I k)) (J l)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, BI, BJ, B, frameMatrix_apply,
    RCLike.star_def, inner_conj_symm, toMatrix_orthonormalBasis_apply,
    projKernelMatrix_apply] using hBB

/-- **Discrete mean exterior projection theorem (`Theorem 1.1`)**: on the exterior algebra
$\bigwedge E$, the expected exterior-algebra endomorphism $\bigwedge \mathsf{P}_{\mathsf{X}}$
under the discrete projection-kernel DPP equals $\bigwedge \Pi^H$. -/
theorem discrete_mean_exterior_projection {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E) :
    ∑ X : Finset (Fin d), (discreteDppProb e H X : 𝕜) •
        (ExteriorAlgebra.map (discreteObliqueProj e H X)).toLinearMap =
      (ExteriorAlgebra.map H.starProjection.toLinearMap).toLinearMap := by
  refine e.toBasis.ExteriorAlgebra.ext fun S ↦ ?_
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  let m := S.card
  let s : Set.powersetCard (Fin d) m := Set.powersetCard.ofCard rfl
  have hmap_coe (f : E →ₗ[𝕜] E) :
      ExteriorAlgebra.map f (e.toBasis.ExteriorAlgebra S) =
        ((exteriorPower.map m f (e.toBasis.exteriorPower m s) : ⋀[𝕜]^m E) :
          ExteriorAlgebra 𝕜 E) := by
    change ExteriorAlgebra.map f (e.toBasis.ExteriorAlgebra (s : Finset (Fin d))) = _
    rw [ExteriorAlgebra.basis_eq_coe_basis e.toBasis s, exteriorPower.coe_map]
  simp_rw [hmap_coe, ← Submodule.coe_smul]
  rw [← Submodule.coe_sum]
  congr 1
  refine (e.toBasis.exteriorPower m).ext_elem fun t ↦ ?_
  rw [map_sum]
  have hsum_apply : ∀ (U : Finset (Finset (Fin d)))
      (g : Finset (Fin d) → (Set.powersetCard (Fin d) m →₀ 𝕜)),
      (∑ x ∈ U, g x) t = ∑ x ∈ U, g x t := by
    intro U g
    induction U using Finset.induction_on with
    | empty => simp
    | insert a U ha _ => simp [Finset.sum_insert ha]
  rw [hsum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hcoord (f : E →ₗ[𝕜] E) :
      (e.toBasis.exteriorPower m).repr (exteriorPower.map m f (e.toBasis.exteriorPower m s)) t =
        ((LinearMap.toMatrix e.toBasis e.toBasis f).submatrix
          (t.1.orderEmbOfFin (Set.powersetCard.card_eq t)).toEmbedding
          (S.orderEmbOfFin rfl).toEmbedding).det := by
    rw [exteriorPower.basis_repr_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti,
      ← Matrix.det_transpose]
    congr 1
    ext i j
    simp [Set.powersetCard.ofFinEmbEquiv_symm_apply, LinearMap.toMatrix_apply,
      Module.Basis.coord_apply, s]
  simp_rw [hcoord]
  exact discrete_mean_projection_minor e H m
    (t.1.orderEmbOfFin (Set.powersetCard.card_eq t)).toEmbedding (S.orderEmbOfFin rfl).toEmbedding

/-- Pointwise evaluation of `discrete_mean_exterior_projection` on any multivector $\omega \in
\bigwedge E$. -/
theorem discrete_mean_exterior_projection_apply {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ}
    (e : OrthonormalBasis (Fin d) 𝕜 E) (H : Submodule 𝕜 E) (ω : ExteriorAlgebra 𝕜 E) :
    ∑ X : Finset (Fin d), (discreteDppProb e H X : 𝕜) •
        ExteriorAlgebra.map (discreteObliqueProj e H X) ω =
      ExteriorAlgebra.map H.starProjection.toLinearMap ω := by
  have h := DFunLike.congr_fun (discrete_mean_exterior_projection e H) ω
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply] using h

end Papers.arxiv_2203_04628
