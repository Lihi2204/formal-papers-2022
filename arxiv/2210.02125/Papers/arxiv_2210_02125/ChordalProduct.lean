module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Álvarez-Vizoso, Carlos Beltrán,
   Diego Cuevas, Ignacio Santamarıa, Vit Tucek, Gunnar Peters, "Statistical characterization of
   the chordal product determinant of Grassmannian codes", arXiv:2210.02125 (v1),
   https://arxiv.org/abs/2210.02125. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.ExteriorPower.DisjointnessAngle
public import PaperLib.Topology.Grassmannian.ChordalMetric
public import PaperLib.Topology.Grassmannian.Homogeneous
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Chordal Product Determinant, Energy, MIMO Channel Model, and Affine-Chart Stiefel Representatives

This module formalizes Section 1 (including Subsection 1.1 ) and the
algebraic foundation of Section 2 (`Gilbert.tex`) and Appendix A (,
`appendix.tex`) of *Statistical characterization of the chordal product determinant of
Grassmannian codes* (`arXiv:2210.02125v1`):

1. **Stiefel representatives and the chordal product determinant** (,
   `Gilbert.tex:98–112, 213–217`):
   `IsStiefelMatrix`, `stiefelToGrassmannian`, `chordalProductMatrix`, and the intrinsic
   Grassmannian invariant `chordalProduct` on `TauCeti.finiteGrassmannian ℂ M T`, together with the
   bridge `chordalProductMatrix_eq_ofReal_chordalProduct`, symmetry `chordalProduct_comm` /
   `chordalProductMatrix_comm_of_isStiefelMatrix`, principal-sine and principal-cosine product
   formulas (equation (2), `Gilbert.tex:102–104`), right-$\mathcal{U}_M$ representative
   independence, left-$\mathcal{U}_T$ rotation invariance, rank-$1$ coincidence with squared chordal
   distance (`Gilbert.tex:213–217`), and an explicit non-metric witness on
   $\mathbb{G}r(2, \mathbb{C}^3)$ where $[A] \ne [B]$ have nontrivial intersection and vanishing
   chordal product (`Gilbert.tex:112`).
2. **Chordal product energy and non-coherent MIMO coding theory** (,
   Subsection 1.1 , , ,
   `Gilbert.tex:96–98, 116–146`):
   `chordalProductEnergy`, the MIMO received-signal model `mimoReceivedSignal`, zero-noise
   indistinguishability of same-span matrices (`Gilbert.tex:125`) and distinguishability of
   disjoint-span codewords, the maximum-likelihood decoder trace identity
   $\mathrm{tr}(Y^H X_j X_j^H Y) = \mathrm{tr}(X_j^H Y Y^H X_j)$, the high-SNR pairwise error
   probability constant `pepHighSnrConst` and asymptotic expression `pepHighSnrAsymptotic`
   (`Gilbert.tex:140`), and the union bound `pepUnionBound_eq_mul_chordalProductEnergy`.
3. **Unitary / Grassmannian volume formulas and affine-chart Stiefel parametrization**
   (Appendix A , , `appendix.tex:4–14, 19–42`;
   Section 2, `Gilbert.tex:270, 283, 294`):
   `unitaryVolume`, `grassmannianVolume` (`grassmannianVolume_eq_unitaryVolume_quotient` matching
   the Riemannian submanifold convention of `Gilbert.tex:283`), the affine-chart representative
   $\binom{I_M}{\tilde A}$ (`affineChartFrameMatrix`, `affineChartGrassmannian`,
   `posDef_one_add_conjTranspose_mul_self`), the normalized Stiefel representative
   $X(\tilde A) = \binom{(I_M + \tilde A^H \tilde A)^{-1/2}}{\tilde A
   (I_M + \tilde A^H \tilde A)^{-1/2}}$ (`stiefelChartMatrix`, `isStiefelMatrix_stiefelChartMatrix`,
   `stiefelToGrassmannian_stiefelChartMatrix`), and the determinant-ratio identity
   (`Gilbert.tex:270`)
   $$\det(I_M - B_0^H X(\tilde A) X(\tilde A)^H B_0) =
   \frac{\det(\tilde A^H \tilde A)}{\det(I_M + \tilde A^H \tilde A)}.$$
-/

@[expose] public section

namespace Papers.arxiv_2210_02125

noncomputable section

open Matrix Module Set Submodule TauCeti TauCeti.finiteGrassmannian
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {M T N K : ℕ}

/-! ### 1. Stiefel Representatives and the Chordal Product Determinant -/

/-- A complex $T \times M$ matrix $A$ is a Stiefel matrix if its columns are orthonormal,
$A^H A = I_M$. -/
abbrev IsStiefelMatrix (A : Matrix (Fin T) (Fin M) ℂ) : Prop :=
  Aᴴ * A = 1

/-- Convert a Stiefel matrix $A \in \mathbb{C}^{T \times M}$ ($A^H A = I_M$) to the
$M$-dimensional subspace $[A] \in \mathbb{G}r(M, \mathbb{C}^T)$ spanned by its columns. -/
def stiefelToGrassmannian (A : Matrix (Fin T) (Fin M) ℂ) (hA : IsStiefelMatrix A) :
    finiteGrassmannian ℂ M T :=
  ofOrthonormalCols A hA

/-- Matrix-level chordal product determinant $\det(I_M - A^H B B^H A)$ of two $T \times M$
complex matrices $A$ and $B$. -/
def chordalProductMatrix (A B : Matrix (Fin T) (Fin M) ℂ) : ℂ :=
  (1 - Aᴴ * B * Bᴴ * A).det

/-- Intrinsic chordal product determinant on $\mathbb{G}r(M, \mathbb{C}^T)$, defined via the
squared subspace disjointness factor `(V.toEuclidean.sinDisjointness W.toEuclidean) ^ 2`. -/
def chordalProduct (V W : finiteGrassmannian ℂ M T) : ℝ :=
  V.toEuclidean.sinDisjointness W.toEuclidean ^ 2

theorem chordalProduct_def (V W : finiteGrassmannian ℂ M T) :
    chordalProduct V W = V.toEuclidean.sinDisjointness W.toEuclidean ^ 2 := rfl

/-- The Gram matrix of the columns of $A : \mathbb{C}^{T \times M}$ in
$\mathrm{EuclideanSpace}\ \mathbb{C}\ (\mathrm{Fin}\ T)$ equals $A^H A$. -/
theorem gram_col_eq_conjTranspose_mul_self (A : Matrix (Fin T) (Fin M) ℂ) :
    Matrix.gram ℂ (fun i : Fin M ↦ (WithLp.toLp 2 (A.col i) : EuclideanSpace ℂ (Fin T))) =
      Aᴴ * A := by
  ext i j
  simp only [Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply, Matrix.col_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- For a Stiefel matrix $B$ ($B^H B = I_M$) and any matrix $A \in \mathbb{C}^{T \times M}$, the
Gram matrix of the orthogonal projections of the columns of $A$ onto $[B]^\perp$ equals
$A^H A - A^H B B^H A$. -/
theorem gram_starProjection_orthogonal_col_eq (A B : Matrix (Fin T) (Fin M) ℂ)
    (hB : IsStiefelMatrix B) :
    Matrix.gram ℂ
        (((stiefelToGrassmannian B hB).toEuclideanᗮ.starProjection :
            EuclideanSpace ℂ (Fin T) → EuclideanSpace ℂ (Fin T)) ∘
          fun i : Fin M ↦ (WithLp.toLp 2 (A.col i) : EuclideanSpace ℂ (Fin T))) =
      Aᴴ * A - Aᴴ * B * Bᴴ * A := by
  set W := (stiefelToGrassmannian B hB).toEuclidean
  have hproj : W.starProjection = Matrix.toEuclideanCLM (𝕜 := ℂ) (B * Bᴴ) :=
    (starProjectionMap_def (stiefelToGrassmannian B hB)).symm.trans
      (starProjectionMap_ofOrthonormalCols B hB)
  ext i j
  change ⟪Wᗮ.starProjection (WithLp.toLp 2 (A.col i)),
      Wᗮ.starProjection (WithLp.toLp 2 (A.col j))⟫_ℂ =
    (Aᴴ * A - Aᴴ * B * Bᴴ * A) i j
  have horth (v : EuclideanSpace ℂ (Fin T)) :
      Wᗮ.starProjection v = v - W.starProjection v :=
    eq_sub_of_add_eq' (W.starProjection_add_starProjection_orthogonal v)
  have hidem : Wᗮ.starProjection (Wᗮ.starProjection (WithLp.toLp 2 (A.col j))) =
      Wᗮ.starProjection (WithLp.toLp 2 (A.col j)) :=
    Wᗮ.starProjection_eq_self_iff.2 (Wᗮ.starProjection_apply_mem _)
  rw [Wᗮ.inner_starProjection_left_eq_right, hidem, horth, inner_sub_right, hproj]
  have h1 : ⟪(WithLp.toLp 2 (A.col i) : EuclideanSpace ℂ (Fin T)),
      (WithLp.toLp 2 (A.col j) : EuclideanSpace ℂ (Fin T))⟫_ℂ = (Aᴴ * A) i j := by
    rw [← gram_col_eq_conjTranspose_mul_self A, Matrix.gram_apply]
  have h2 : ⟪(WithLp.toLp 2 (A.col i) : EuclideanSpace ℂ (Fin T)),
      Matrix.toEuclideanCLM (𝕜 := ℂ) (B * Bᴴ) (WithLp.toLp 2 (A.col j))⟫_ℂ =
      (Aᴴ * B * Bᴴ * A) i j := by
    calc ⟪(WithLp.toLp 2 (A.col i) : EuclideanSpace ℂ (Fin T)),
          Matrix.toEuclideanCLM (𝕜 := ℂ) (B * Bᴴ) (WithLp.toLp 2 (A.col j))⟫_ℂ
        = ∑ k : Fin T, ((B * Bᴴ) *ᵥ A.col j) k * star (A k i) := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun k _ ↦ rfl
      _ = (Aᴴ * ((B * Bᴴ) * A)) i j := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.conjTranspose_apply, mul_comm]
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]
      _ = (Aᴴ * B * Bᴴ * A) i j := by
          simp only [Matrix.mul_assoc]
  rw [h1, h2, Matrix.sub_apply]

/-- For Stiefel matrices $A, B \in \mathbb{C}^{T \times M}$ ($A^H A = B^H B = I_M$), the matrix
determinant $\det(I_M - A^H B B^H A)$ equals the intrinsic Grassmannian chordal product
`chordalProduct [A] [B]`. -/
theorem chordalProductMatrix_eq_ofReal_chordalProduct {A B : Matrix (Fin T) (Fin M) ℂ}
    (hA : IsStiefelMatrix A) (hB : IsStiefelMatrix B) :
    chordalProductMatrix A B =
      ((chordalProduct (stiefelToGrassmannian A hA) (stiefelToGrassmannian B hB) : ℝ) : ℂ) := by
  let u : Fin M → EuclideanSpace ℂ (Fin T) := fun i ↦ WithLp.toLp 2 (A.col i)
  have hu_mem : ∀ i, u i ∈ (stiefelToGrassmannian A hA).toEuclidean := by
    intro i
    rw [stiefelToGrassmannian, toEuclidean_ofOrthonormalCols]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hfin : M = finrank ℂ (stiefelToGrassmannian A hA).toEuclidean :=
    (finrank_toEuclidean _).symm
  have hdet := Matrix.det_gram_starProjection_orthogonal
    (stiefelToGrassmannian A hA).toEuclidean (stiefelToGrassmannian B hB).toEuclidean hfin hu_mem
  have hgram_u : Matrix.gram ℂ u = 1 :=
    (gram_col_eq_conjTranspose_mul_self A).trans hA
  have hgram_proj : Matrix.gram ℂ
      ((stiefelToGrassmannian B hB).toEuclideanᗮ.starProjection ∘ u) = 1 - Aᴴ * B * Bᴴ * A := by
    rw [gram_starProjection_orthogonal_col_eq A B hB, hA]
  rw [hgram_proj, hgram_u, Matrix.det_one, mul_one] at hdet
  exact hdet

/-- Extracting the real value of $\det(I_M - A^H B B^H A)$ gives `chordalProduct`. -/
theorem chordalProduct_stiefelToGrassmannian {A B : Matrix (Fin T) (Fin M) ℂ}
    (hA : IsStiefelMatrix A) (hB : IsStiefelMatrix B) :
    chordalProduct (stiefelToGrassmannian A hA) (stiefelToGrassmannian B hB) =
      (chordalProductMatrix A B).re := by
  rw [chordalProductMatrix_eq_ofReal_chordalProduct hA hB, Complex.ofReal_re]

/-- Symmetry of the chordal product on $\mathbb{G}r(M, \mathbb{C}^T)$. -/
theorem chordalProduct_comm (V W : finiteGrassmannian ℂ M T) :
    chordalProduct V W = chordalProduct W V := by
  rw [chordalProduct_def, chordalProduct_def, Submodule.sinDisjointness_comm]

/-- Symmetry of the matrix chordal product determinant $\det(I_M - A^H B B^H A) =
\det(I_M - B^H A A^H B)$ for Stiefel matrices $A, B$. -/
theorem chordalProductMatrix_comm_of_isStiefelMatrix {A B : Matrix (Fin T) (Fin M) ℂ}
    (hA : IsStiefelMatrix A) (hB : IsStiefelMatrix B) :
    chordalProductMatrix A B = chordalProductMatrix B A := by
  rw [chordalProductMatrix_eq_ofReal_chordalProduct hA hB,
    chordalProductMatrix_eq_ofReal_chordalProduct hB hA, chordalProduct_comm]

/-- Nonnegativity $0 \le \mathrm{chordalProduct}(V, W)$. -/
theorem chordalProduct_nonneg (V W : finiteGrassmannian ℂ M T) :
    0 ≤ chordalProduct V W :=
  sq_nonneg _

/-- Upper bound $\mathrm{chordalProduct}(V, W) \le 1$. -/
theorem chordalProduct_le_one (V W : finiteGrassmannian ℂ M T) :
    chordalProduct V W ≤ 1 :=
  pow_le_one₀ (Submodule.sinDisjointness_nonneg _ _) (Submodule.sinDisjointness_le_one _ _)

/-- `chordalProduct V W` lies in $[0, 1]$. -/
theorem chordalProduct_mem_Icc (V W : finiteGrassmannian ℂ M T) :
    chordalProduct V W ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨chordalProduct_nonneg V W, chordalProduct_le_one V W⟩

/-- The chordal product vanishes if and only if $V$ and $W$ have nontrivial intersection. -/
@[simp]
theorem chordalProduct_eq_zero_iff (V W : finiteGrassmannian ℂ M T) :
    chordalProduct V W = 0 ↔ V.toEuclidean ⊓ W.toEuclidean ≠ ⊥ := by
  rw [chordalProduct_def, sq_eq_zero_iff, Submodule.sinDisjointness_eq_zero_iff]

/-- The chordal product is strictly positive if and only if $V$ and $W$ have trivial
intersection. -/
theorem chordalProduct_pos_iff (V W : finiteGrassmannian ℂ M T) :
    0 < chordalProduct V W ↔ Disjoint V.toEuclidean W.toEuclidean := by
  rw [chordalProduct_def, sq_pos_iff, ne_eq, Submodule.sinDisjointness_eq_zero_iff, not_not,
    disjoint_iff]

/-- The chordal product equals $1$ if and only if $V$ and $W$ are orthogonal. -/
@[simp]
theorem chordalProduct_eq_one_iff (V W : finiteGrassmannian ℂ M T) :
    chordalProduct V W = 1 ↔ V.toEuclidean ⟂ W.toEuclidean := by
  rw [chordalProduct_def,
    pow_eq_one_iff_of_nonneg (Submodule.sinDisjointness_nonneg _ _) two_ne_zero,
    Submodule.sinDisjointness_eq_one_iff]

/-- For $M > 0$, the chordal product of any plane $V$ with itself vanishes. -/
theorem chordalProduct_self_of_pos (hM : 0 < M) (V : finiteGrassmannian ℂ M T) :
    chordalProduct V V = 0 := by
  rw [chordalProduct_def,
    Submodule.sinDisjointness_self_of_finrank_pos _ (by rwa [finrank_toEuclidean]),
    zero_pow two_ne_zero]

/-- **Principal-sine product formula**:
$$\det(I_M - X_i^H X_j X_j^H X_i) = \prod_{k=0}^{M-1} \sin^2 \theta_k([X_i], [X_j]).$$ -/
theorem chordalProduct_eq_prod_sq_principalSines (V W : finiteGrassmannian ℂ M T) :
    chordalProduct V W =
      ∏ i ∈ Finset.range M, V.toEuclidean.principalSines W.toEuclidean i ^ 2 := by
  rw [chordalProduct_def, Submodule.sinDisjointness_eq_prod_principalSines,
    finrank_toEuclidean, Finset.prod_pow]

/-- **Principal-cosine product formula**:
$$\det(I_M - X_i^H X_j X_j^H X_i) = \prod_{k=0}^{M-1} (1 - \cos^2 \theta_k([X_i], [X_j])).$$ -/
theorem chordalProduct_eq_prod_one_sub_sq_principalCosines (V W : finiteGrassmannian ℂ M T) :
    chordalProduct V W =
      ∏ i ∈ Finset.range M, (1 - V.toEuclidean.principalCosines W.toEuclidean i ^ 2) := by
  rw [chordalProduct_def, Submodule.sinDisjointness_eq_prod_principalCosines,
    finrank_toEuclidean, finrank_toEuclidean, min_self, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ Real.sq_sqrt ?_
  have h0 := V.toEuclidean.principalCosines_nonneg W.toEuclidean i
  have h1 := V.toEuclidean.principalCosines_le_one W.toEuclidean i
  nlinarith

/-- In projective space ($M = 1$), the chordal product determinant coincides with the squared
chordal distance `chordalDist V W ^ 2 = sin^2 θ`. -/
theorem chordalProduct_rank_one_eq_sq_chordalDist (V W : finiteGrassmannian ℂ 1 T) :
    chordalProduct V W = chordalDist V W ^ 2 := by
  rw [chordalProduct_eq_prod_sq_principalSines, Finset.prod_range_one,
    sq_chordalDist_eq_sum_sq_principalSines]
  have hsupp : (V.toEuclidean.principalSines W.toEuclidean).support ⊆ {0} := by
    intro k hk
    rw [Finset.mem_singleton]
    by_contra hk0
    have hle : finrank ℂ V.toEuclidean ≤ k := by
      rw [finrank_toEuclidean]
      omega
    exact Finsupp.mem_support_iff.mp hk
      (V.toEuclidean.principalSines_of_finrank_le W.toEuclidean hle)
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp), Finset.sum_singleton]

/-- Right multiplication of a Stiefel matrix by $U \in \mathcal{U}_M$ preserves the Stiefel
property. -/
theorem isStiefelMatrix_mul_unitary {A : Matrix (Fin T) (Fin M) ℂ} (hA : IsStiefelMatrix A)
    (U : Matrix.unitaryGroup (Fin M) ℂ) :
    IsStiefelMatrix (A * (U : Matrix (Fin M) (Fin M) ℂ)) :=
  conjTranspose_mul_self_mul_unitary hA U

/-- Right multiplication of a Stiefel matrix by $U \in \mathcal{U}_M$ represents the same element of
$\mathbb{G}r(M, \mathbb{C}^T)$. -/
theorem stiefelToGrassmannian_mul_unitary {A : Matrix (Fin T) (Fin M) ℂ} (hA : IsStiefelMatrix A)
    (U : Matrix.unitaryGroup (Fin M) ℂ) :
    stiefelToGrassmannian (A * (U : Matrix (Fin M) (Fin M) ℂ))
        (isStiefelMatrix_mul_unitary hA U) =
      stiefelToGrassmannian A hA :=
  ofOrthonormalCols_mul_unitary hA U

/-- Right multiplication by $U_1, U_2 \in \mathcal{U}_M$ leaves the matrix chordal product
determinant $\det(I_M - A^H B B^H A)$ invariant. -/
theorem chordalProductMatrix_mul_unitary (A B : Matrix (Fin T) (Fin M) ℂ)
    (U₁ U₂ : Matrix.unitaryGroup (Fin M) ℂ) :
    chordalProductMatrix (A * (U₁ : Matrix (Fin M) (Fin M) ℂ))
        (B * (U₂ : Matrix (Fin M) (Fin M) ℂ)) =
      chordalProductMatrix A B := by
  have hB : (B * (U₂ : Matrix (Fin M) (Fin M) ℂ)) * (B * (U₂ : Matrix (Fin M) (Fin M) ℂ))ᴴ =
      B * Bᴴ := proj_mul_unitary B U₂
  have hU₁' : (U₁ : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U₁ : Matrix (Fin M) (Fin M) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 U₁.2
  unfold chordalProductMatrix
  have hmid : (A * (U₁ : Matrix (Fin M) (Fin M) ℂ))ᴴ * (B * (U₂ : Matrix (Fin M) (Fin M) ℂ)) *
        (B * (U₂ : Matrix (Fin M) (Fin M) ℂ))ᴴ * (A * (U₁ : Matrix (Fin M) (Fin M) ℂ)) =
      (U₁ : Matrix (Fin M) (Fin M) ℂ)ᴴ * (Aᴴ * B * Bᴴ * A) * (U₁ : Matrix (Fin M) (Fin M) ℂ) := by
    calc (A * (U₁ : Matrix (Fin M) (Fin M) ℂ))ᴴ * (B * (U₂ : Matrix (Fin M) (Fin M) ℂ)) *
          (B * (U₂ : Matrix (Fin M) (Fin M) ℂ))ᴴ * (A * (U₁ : Matrix (Fin M) (Fin M) ℂ))
        = (A * (U₁ : Matrix (Fin M) (Fin M) ℂ))ᴴ *
            ((B * (U₂ : Matrix (Fin M) (Fin M) ℂ)) * (B * (U₂ : Matrix (Fin M) (Fin M) ℂ))ᴴ) *
            (A * (U₁ : Matrix (Fin M) (Fin M) ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = (U₁ : Matrix (Fin M) (Fin M) ℂ)ᴴ * (Aᴴ * B * Bᴴ * A) *
            (U₁ : Matrix (Fin M) (Fin M) ℂ) := by
          rw [hB, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
  have hconj : 1 - (U₁ : Matrix (Fin M) (Fin M) ℂ)ᴴ * (Aᴴ * B * Bᴴ * A) *
        (U₁ : Matrix (Fin M) (Fin M) ℂ) =
      (U₁ : Matrix (Fin M) (Fin M) ℂ)ᴴ * (1 - Aᴴ * B * Bᴴ * A) *
        (U₁ : Matrix (Fin M) (Fin M) ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU₁']
  rw [hmid, hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU₁',
    Matrix.det_one, one_mul]

/-- Left multiplication of a Stiefel matrix by $U \in \mathcal{U}_T$ preserves the Stiefel
property. -/
theorem isStiefelMatrix_unitary_mul {A : Matrix (Fin T) (Fin M) ℂ} (hA : IsStiefelMatrix A)
    (U : Matrix.unitaryGroup (Fin T) ℂ) :
    IsStiefelMatrix ((U : Matrix (Fin T) (Fin T) ℂ) * A) := by
  have hU : (U : Matrix (Fin T) (Fin T) ℂ)ᴴ * (U : Matrix (Fin T) (Fin T) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 U.2
  unfold IsStiefelMatrix
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (U : Matrix (Fin T) (Fin T) ℂ)ᴴ, hU, Matrix.one_mul, hA]

/-- Left multiplication of $A, B$ by $U \in \mathcal{U}_T$ leaves $\det(I_M - A^H B B^H A)$
invariant. -/
theorem chordalProductMatrix_unitary_mul (U : Matrix.unitaryGroup (Fin T) ℂ)
    (A B : Matrix (Fin T) (Fin M) ℂ) :
    chordalProductMatrix ((U : Matrix (Fin T) (Fin T) ℂ) * A)
        ((U : Matrix (Fin T) (Fin T) ℂ) * B) =
      chordalProductMatrix A B := by
  have hU : (U : Matrix (Fin T) (Fin T) ℂ)ᴴ * (U : Matrix (Fin T) (Fin T) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 U.2
  unfold chordalProductMatrix
  have hAB : ((U : Matrix (Fin T) (Fin T) ℂ) * A)ᴴ * ((U : Matrix (Fin T) (Fin T) ℂ) * B) =
      Aᴴ * B := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U : Matrix (Fin T) (Fin T) ℂ)ᴴ, hU, Matrix.one_mul]
  have hBA : ((U : Matrix (Fin T) (Fin T) ℂ) * B)ᴴ * ((U : Matrix (Fin T) (Fin T) ℂ) * A) =
      Bᴴ * A := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U : Matrix (Fin T) (Fin T) ℂ)ᴴ, hU, Matrix.one_mul]
  rw [hAB, Matrix.mul_assoc (Aᴴ * B), hBA, ← Matrix.mul_assoc]

/-- Left multiplication of a Stiefel representative $A$ by $U \in \mathcal{U}_T$ corresponds to the
left unitary action $U \cdot [A]$ on $\mathbb{G}r(M, \mathbb{C}^T)$. -/
theorem stiefelToGrassmannian_unitary_mul {A : Matrix (Fin T) (Fin M) ℂ} (hA : IsStiefelMatrix A)
    (U : Matrix.unitaryGroup (Fin T) ℂ) :
    stiefelToGrassmannian ((U : Matrix (Fin T) (Fin T) ℂ) * A)
        (isStiefelMatrix_unitary_mul hA U) =
      U • stiefelToGrassmannian A hA := by
  let f : finiteOrthonormalFrame ℂ M T :=
    ⟨fun j ↦ A.col j, orthonormal_col_of_conjTranspose_mul_self hA⟩
  have hcol : (⟨fun j ↦ ((U : Matrix (Fin T) (Fin T) ℂ) * A).col j,
      orthonormal_col_of_conjTranspose_mul_self (isStiefelMatrix_unitary_mul hA U)⟩ :
        finiteOrthonormalFrame ℂ M T) =
      finiteOrthonormalFrame.unitaryMap U f := by
    ext j k
    simp [f, Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  change frameSpan (finiteOrthonormalFrame.toFullRankFrame _) = U • frameSpan f.toFullRankFrame
  rw [hcol, frameSpan_toFullRankFrame_unitaryMap]

private lemma isStiefelMatrix_of_orthonormalFrame (f : finiteOrthonormalFrame ℂ M T) :
    IsStiefelMatrix (Matrix.of fun i j ↦ f.1 j i) := by
  ext i j
  have hij := orthonormal_iff_ite.mp f.2 i j
  rw [PiLp.inner_apply] at hij
  rw [Matrix.mul_apply, Matrix.one_apply, ← hij]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.conjTranspose_apply, RCLike.star_def, mul_comm]

/-- **Left $\mathcal{U}_T$-invariance of `chordalProduct`** on $\mathbb{G}r(M, \mathbb{C}^T)$. -/
@[simp]
theorem chordalProduct_unitary_smul (U : Matrix.unitaryGroup (Fin T) ℂ)
    (V W : finiteGrassmannian ℂ M T) :
    chordalProduct (U • V) (U • W) = chordalProduct V W := by
  obtain ⟨fV, hfV⟩ := frameSpan_toFullRankFrame_surjective V
  obtain ⟨fW, hfW⟩ := frameSpan_toFullRankFrame_surjective W
  let A : Matrix (Fin T) (Fin M) ℂ := Matrix.of fun i j ↦ fV.1 j i
  let B : Matrix (Fin T) (Fin M) ℂ := Matrix.of fun i j ↦ fW.1 j i
  have hA : IsStiefelMatrix A := isStiefelMatrix_of_orthonormalFrame fV
  have hB : IsStiefelMatrix B := isStiefelMatrix_of_orthonormalFrame fW
  have hAV : stiefelToGrassmannian A hA = V := by rw [← hfV]; rfl
  have hBW : stiefelToGrassmannian B hB = W := by rw [← hfW]; rfl
  rw [← hAV, ← hBW, ← stiefelToGrassmannian_unitary_mul, ← stiefelToGrassmannian_unitary_mul,
    chordalProduct_stiefelToGrassmannian, chordalProduct_stiefelToGrassmannian,
    chordalProductMatrix_unitary_mul]

/-- Continuity of `chordalProduct` on $\mathbb{G}r(M, \mathbb{C}^T) \times
\mathbb{G}r(M, \mathbb{C}^T)$. -/
@[fun_prop]
theorem continuous_chordalProduct :
    Continuous fun p : finiteGrassmannian ℂ M T × finiteGrassmannian ℂ M T ↦
      chordalProduct p.1 p.2 := by
  have hq : IsOpenQuotientMap
      (Prod.map (fun f : finiteOrthonormalFrame ℂ M T ↦ frameSpan f.toFullRankFrame)
        (fun g : finiteOrthonormalFrame ℂ M T ↦ frameSpan g.toFullRankFrame)) :=
    isOpenQuotientMap_frameSpan_toFullRankFrame.prodMap
      isOpenQuotientMap_frameSpan_toFullRankFrame
  rw [← hq.continuous_comp_iff]
  let toMat (f : finiteOrthonormalFrame ℂ M T) : Matrix (Fin T) (Fin M) ℂ :=
    Matrix.of fun i j ↦ f.1 j i
  have htoMat : Continuous toMat :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)
  have heq : ((fun p : finiteGrassmannian ℂ M T × finiteGrassmannian ℂ M T ↦
        chordalProduct p.1 p.2) ∘
      Prod.map (fun f : finiteOrthonormalFrame ℂ M T ↦ frameSpan f.toFullRankFrame)
        (fun g : finiteOrthonormalFrame ℂ M T ↦ frameSpan g.toFullRankFrame)) =
      fun p ↦ (chordalProductMatrix (toMat p.1) (toMat p.2)).re := by
    funext ⟨f, g⟩
    exact chordalProduct_stiefelToGrassmannian
      (isStiefelMatrix_of_orthonormalFrame f) (isStiefelMatrix_of_orthonormalFrame g)
  rw [heq]
  have hA : Continuous (fun p : finiteOrthonormalFrame ℂ M T × finiteOrthonormalFrame ℂ M T ↦
      toMat p.1) := htoMat.comp continuous_fst
  have hB : Continuous (fun p : finiteOrthonormalFrame ℂ M T × finiteOrthonormalFrame ℂ M T ↦
      toMat p.2) := htoMat.comp continuous_snd
  exact Complex.continuous_re.comp
    ((continuous_const.sub (((hA.matrix_conjTranspose.matrix_mul hB).matrix_mul
      hB.matrix_conjTranspose).matrix_mul hA)).matrix_det)

/-- **Non-metric witness**: in $\mathbb{G}r(2, \mathbb{C}^3)$, there exist two distinct
$2$-planes $V \ne W$ (sharing the first coordinate axis) whose chordal product determinant
vanishes, $\mathrm{chordalProduct}(V, W) = 0$. -/
theorem exists_ne_and_chordalProduct_eq_zero :
    ∃ V W : finiteGrassmannian ℂ 2 3, V ≠ W ∧ chordalProduct V W = 0 := by
  let V : finiteGrassmannian ℂ 2 3 := basePlane ℂ (by decide : 2 ≤ 3)
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) (2 : Fin 3)
  let W : finiteGrassmannian ℂ 2 3 := permEquiv σ V
  refine ⟨V, W, ?_, ?_⟩
  · intro hVW
    have hmemV : (Pi.single (1 : Fin 3) 1 : Fin 3 → ℂ) ∈ V.1 := by
      rw [mem_basePlane_iff]
      intro k hk
      have hk2 : k = 2 := by omega
      subst hk2
      exact Pi.single_eq_of_ne (by decide) 1
    have hmemW : (Pi.single (1 : Fin 3) 1 : Fin 3 → ℂ) ∉ W.1 := by
      dsimp only [W]
      rw [mem_permEquiv_iff, mem_basePlane_iff]
      intro h
      have h2 := h (2 : Fin 3) (by decide)
      have hswap : σ (2 : Fin 3) = 1 := by decide
      rw [hswap, Pi.single_eq_same] at h2
      exact one_ne_zero h2
    rw [hVW] at hmemV
    exact hmemW hmemV
  · rw [chordalProduct_eq_zero_iff]
    let e0 : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (Pi.single (0 : Fin 3) 1)
    have he0_ne : e0 ≠ 0 := by
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) h
      simp [e0] at h0
    have he0V : e0 ∈ V.toEuclidean := by
      rw [mem_toEuclidean, mem_basePlane_iff]
      intro k hk
      have hk2 : k = 2 := by omega
      subst hk2
      exact Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0) 1
    have he0W : e0 ∈ W.toEuclidean := by
      rw [mem_toEuclidean]
      dsimp only [W]
      rw [mem_permEquiv_iff, mem_basePlane_iff]
      intro k hk
      have hk2 : k = 2 := by omega
      subst hk2
      have hswap : σ (2 : Fin 3) = 1 := by decide
      rw [hswap]
      exact Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0) 1
    intro hbot
    exact he0_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_inf.mpr ⟨he0V, he0W⟩))

/-! ### 2. Chordal Product Energy, MIMO Channel Model, and PEP Union Bound -/

/-- **Chordal product energy** with parameter $N$ of a Grassmannian code
$[X_1], \dots, [X_K] \in \mathbb{G}r(M, \mathbb{C}^T)$:
$$\mathcal{E}(X_1, \dots, X_K) = \sum_{i \ne j} \det(I_M - X_i^H X_j X_j^H X_i)^{-N}.$$ -/
def chordalProductEnergy (N : ℕ) (X : Fin K → finiteGrassmannian ℂ M T) : ℝ :=
  ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, (chordalProduct (X i) (X j)) ^ (-(N : ℝ))

theorem chordalProductEnergy_def (N : ℕ) (X : Fin K → finiteGrassmannian ℂ M T) :
    chordalProductEnergy N X =
      ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, (chordalProduct (X i) (X j)) ^ (-(N : ℝ)) := rfl

/-- Nonnegativity of the chordal product energy. -/
theorem chordalProductEnergy_nonneg (N : ℕ) (X : Fin K → finiteGrassmannian ℂ M T) :
    0 ≤ chordalProductEnergy N X :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Real.rpow_nonneg (chordalProduct_nonneg (X i) (X j)) _

/-- Non-coherent MIMO received signal model:
$$Y = X H + \sqrt{\frac{M}{T \rho}}\, W,$$
where $X \in \mathbb{C}^{T \times M}$ is the transmitted matrix,
$H \in \mathbb{C}^{M \times N}$ is the channel matrix, $W \in \mathbb{C}^{T \times N}$ is the
noise matrix, and $\rho$ is the SNR. -/
def mimoReceivedSignal (X : Matrix (Fin T) (Fin M) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (W : Matrix (Fin T) (Fin N) ℂ) (ρ : ℝ) : Matrix (Fin T) (Fin N) ℂ :=
  X * H + (Real.sqrt ((M : ℝ) / ((T : ℝ) * ρ)) : ℂ) • W

/-- In the zero-noise scenario ($W = 0$), the received signal is $Y = X H$. -/
@[simp]
theorem mimoReceivedSignal_zero_noise (X : Matrix (Fin T) (Fin M) ℂ)
    (H : Matrix (Fin M) (Fin N) ℂ) (ρ : ℝ) :
    mimoReceivedSignal X H 0 ρ = X * H := by
  simp [mimoReceivedSignal]

/-- **Zero-noise indistinguishability of representatives of the same subspace**: if $X_1 = X_2 G$
with $G \in \mathrm{GL}_M(\mathbb{C})$ (so $X_1$ and $X_2$ span the same subspace), then for
every channel matrix $H_1 \in \mathbb{C}^{M \times N}$ there exists a channel matrix
$H_2 = G H_1$ of the same rank such that $X_1 H_1 = X_2 H_2$. -/
theorem zeroNoise_indistinguishable_of_right_mul_gl (X₂ : Matrix (Fin T) (Fin M) ℂ)
    (G : GL (Fin M) ℂ) (H₁ : Matrix (Fin M) (Fin N) ℂ) :
    ∃ H₂ : Matrix (Fin M) (Fin N) ℂ,
      ((X₂ * (G : Matrix (Fin M) (Fin M) ℂ)) * H₁ = X₂ * H₂) ∧ H₂.rank = H₁.rank := by
  refine ⟨(G : Matrix (Fin M) (Fin M) ℂ) * H₁, Matrix.mul_assoc _ _ _, ?_⟩
  have h1 : ((G : Matrix (Fin M) (Fin M) ℂ) * H₁).rank ≤ H₁.rank := Matrix.rank_mul_le_right _ _
  have h2 : H₁.rank ≤ ((G : Matrix (Fin M) (Fin M) ℂ) * H₁).rank := by
    have hinv : H₁ = (↑G⁻¹ : Matrix (Fin M) (Fin M) ℂ) * ((G : Matrix (Fin M) (Fin M) ℂ) * H₁) := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    conv_lhs => rw [hinv]
    exact Matrix.rank_mul_le_right _ _
  exact le_antisymm h1 h2

/-- **Zero-noise indistinguishability from equality of column spans**: if two full-column-rank
transmit matrices $X_1, X_2 \in \mathbb{C}^{T \times M}$ have the same column span, then
$X_1 = X_2 G$ for an invertible change-of-basis matrix $G \in \mathrm{GL}_M(\mathbb{C})$, and
hence for every channel $H_1 \in \mathbb{C}^{M \times N}$ there exists a channel $H_2 = G H_1$ of
the same rank such that $X_1 H_1 = X_2 H_2$. -/
theorem zeroNoise_indistinguishable_of_eq_colSpan {X₁ X₂ : Matrix (Fin T) (Fin M) ℂ}
    (hX₁ : LinearIndependent ℂ X₁.col) (hX₂ : LinearIndependent ℂ X₂.col)
    (hspan : LinearMap.range X₁.mulVecLin = LinearMap.range X₂.mulVecLin) :
    (∃ G : GL (Fin M) ℂ, X₁ = X₂ * (G : Matrix (Fin M) (Fin M) ℂ)) ∧
      ∀ H₁ : Matrix (Fin M) (Fin N) ℂ, ∃ H₂ : Matrix (Fin M) (Fin N) ℂ,
        X₁ * H₁ = X₂ * H₂ ∧ H₂.rank = H₁.rank := by
  have hmulVec_eq : ∀ {A : Matrix (Fin T) (Fin M) ℂ}, LinearIndependent ℂ A.col →
      ∀ v : Fin M → ℂ, A *ᵥ v = 0 → v = 0 := by
    intro A hA v hv
    rw [Fintype.linearIndependent_iff] at hA
    refine funext (hA v ?_)
    ext i
    simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using congrFun hv i
  have hmul_cancel : ∀ {A : Matrix (Fin T) (Fin M) ℂ}, LinearIndependent ℂ A.col →
      ∀ C : Matrix (Fin M) (Fin M) ℂ, A * C = A → C = 1 := by
    intro A hA C hC
    ext i j
    have hcol : A *ᵥ (C.col j - Pi.single j 1) = 0 := by
      ext k
      have hk := congrFun (congrFun hC k) j
      simp only [Matrix.mulVec_sub, Matrix.mulVec_single_one, Pi.sub_apply, Pi.zero_apply]
      have hk' : (A *ᵥ C.col j) k = A k j := by
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hk
      rw [hk', Matrix.col_apply, sub_self]
    have hzero := congrFun (hmulVec_eq hA (C.col j - Pi.single j 1) hcol) i
    rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Matrix.col_apply, Pi.single_apply] at hzero
    simpa [Matrix.one_apply, eq_comm] using hzero
  have hex_left : ∀ j : Fin M, ∃ c : Fin M → ℂ, X₂ *ᵥ c = X₁.col j := by
    intro j
    have hmem : X₁.col j ∈ LinearMap.range X₂.mulVecLin := by
      rw [← hspan]
      refine ⟨Pi.single j 1, ?_⟩
      ext k
      simp
    simpa [Matrix.mulVecLin_apply] using hmem
  have hex_right : ∀ j : Fin M, ∃ c : Fin M → ℂ, X₁ *ᵥ c = X₂.col j := by
    intro j
    have hmem : X₂.col j ∈ LinearMap.range X₁.mulVecLin := by
      rw [hspan]
      refine ⟨Pi.single j 1, ?_⟩
      ext k
      simp
    simpa [Matrix.mulVecLin_apply] using hmem
  let G₀ : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j ↦ (hex_left j).choose i
  let G₁ : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j ↦ (hex_right j).choose i
  have hG₀ : X₂ * G₀ = X₁ := by
    ext k j
    have hj := congrFun (hex_left j).choose_spec k
    simpa [G₀, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hj
  have hG₁ : X₁ * G₁ = X₂ := by
    ext k j
    have hj := congrFun (hex_right j).choose_spec k
    simpa [G₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hj
  have h01 : G₀ * G₁ = 1 := hmul_cancel hX₂ _ (by rw [← Matrix.mul_assoc, hG₀, hG₁])
  have h10 : G₁ * G₀ = 1 := hmul_cancel hX₁ _ (by rw [← Matrix.mul_assoc, hG₁, hG₀])
  let G : GL (Fin M) ℂ := ⟨G₀, G₁, h01, h10⟩
  refine ⟨⟨G, hG₀.symm⟩, fun H₁ ↦ ?_⟩
  rw [← hG₀]
  exact zeroNoise_indistinguishable_of_right_mul_gl X₂ G H₁

/-- **Zero-noise subspace identifiability**: if $X_1, X_2 \in \mathbb{C}^{T \times M}$ have
disjoint column spans ($\mathrm{range}(X_1) \sqcap \mathrm{range}(X_2) = \perp$), then for any
channel $H \in \mathbb{C}^{M \times N}$ producing a nonzero received signal $Y = X_1 H \ne 0$,
the column span of $Y$ intersects $\mathrm{range}(X_1)$ nontrivially while intersecting
$\mathrm{range}(X_2)$ trivially. -/
theorem zeroNoise_identifiable_of_disjoint {X₁ X₂ : Matrix (Fin T) (Fin M) ℂ}
    (hdisj : Disjoint (LinearMap.range X₁.mulVecLin) (LinearMap.range X₂.mulVecLin))
    {H : Matrix (Fin M) (Fin N) ℂ} (hY : X₁ * H ≠ 0) :
    LinearMap.range (X₁ * H).mulVecLin ⊓ LinearMap.range X₁.mulVecLin ≠ ⊥ ∧
      LinearMap.range (X₁ * H).mulVecLin ⊓ LinearMap.range X₂.mulVecLin = ⊥ := by
  have hle : LinearMap.range (X₁ * H).mulVecLin ≤ LinearMap.range X₁.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨H *ᵥ v, by simp [Matrix.mulVec_mulVec]⟩
  refine ⟨?_, ?_⟩
  · rw [inf_of_le_left hle]
    intro hbot
    apply hY
    ext i j
    have hcol : (X₁ * H).mulVecLin (Pi.single j 1) ∈ LinearMap.range (X₁ * H).mulVecLin :=
      ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hcol
    have hcol_i := congrFun hcol i
    rwa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply] at hcol_i
  · rw [← disjoint_iff]
    exact hdisj.mono_left hle

/-- **Maximum-likelihood decoder trace identity**:
$$\mathrm{tr}(Y^H X_j X_j^H Y) = \mathrm{tr}(X_j^H Y Y^H X_j).$$ -/
theorem mlDecoderTrace_eq (Y : Matrix (Fin T) (Fin N) ℂ) (X : Matrix (Fin T) (Fin M) ℂ) :
    (Yᴴ * X * Xᴴ * Y).trace = (Xᴴ * Y * Yᴴ * X).trace := by
  calc (Yᴴ * X * Xᴴ * Y).trace
      = ((Yᴴ * X) * (Xᴴ * Y)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Xᴴ * Y) * (Yᴴ * X)).trace := Matrix.trace_mul_comm (Yᴴ * X) (Xᴴ * Y)
    _ = (Xᴴ * Y * Yᴴ * X).trace := by simp only [Matrix.mul_assoc]

/-- The high-SNR pairwise error probability constant:
$$C = \frac{1}{2} \left(\frac{4M}{T}\right)^{NM} \frac{(2NM - 1)!!}{(2NM)!!}.$$ -/
def pepHighSnrConst (T M N : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (4 * (M : ℝ) / (T : ℝ)) ^ (N * M) *
    (((2 * N * M - 1).doubleFactorial : ℝ) / ((2 * N * M).doubleFactorial : ℝ))

theorem pepHighSnrConst_def (T M N : ℕ) :
    pepHighSnrConst T M N =
      (1 / 2 : ℝ) * (4 * (M : ℝ) / (T : ℝ)) ^ (N * M) *
        (((2 * N * M - 1).doubleFactorial : ℝ) / ((2 * N * M).doubleFactorial : ℝ)) := rfl

/-- Positivity of the high-SNR PEP constant $C > 0$ for $M, T \ge 1$. -/
theorem pepHighSnrConst_pos (hM : 0 < M) (hT : 0 < T) (N : ℕ) :
    0 < pepHighSnrConst T M N := by
  unfold pepHighSnrConst
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdf1 : (0 : ℝ) < ((2 * N * M - 1).doubleFactorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have hdf2 : (0 : ℝ) < ((2 * N * M).doubleFactorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  positivity

/-- High-SNR asymptotic pairwise error probability:
$$P_e^{\mathrm{asymp}}(X_1, X_2, \rho) =
C \rho^{-NM} \det(I_M - X_1^H X_2 X_2^H X_1)^{-N}.$$ -/
def pepHighSnrAsymptotic (T M N : ℕ) (ρ : ℝ) (V W : finiteGrassmannian ℂ M T) : ℝ :=
  pepHighSnrConst T M N * ρ ^ (-(N * M : ℝ)) * (chordalProduct V W) ^ (-(N : ℝ))

/-- Non-degeneracy of `pepHighSnrAsymptotic`: when $M, T \ge 1$, $\rho > 0$, and the subspaces
$V, W$ have trivial intersection, `pepHighSnrAsymptotic` is strictly positive (avoiding
division-by-zero / $0^{-N}$ totalization). -/
theorem pepHighSnrAsymptotic_pos (hM : 0 < M) (hT : 0 < T) (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {V W : finiteGrassmannian ℂ M T} (hdisj : Disjoint V.toEuclidean W.toEuclidean) :
    0 < pepHighSnrAsymptotic T M N ρ V W := by
  unfold pepHighSnrAsymptotic
  have hC := pepHighSnrConst_pos hM hT N
  have hcp := (chordalProduct_pos_iff V W).mpr hdisj
  positivity

/-- Non-degeneracy of `chordalProductEnergy` for any code of size $K \ge 2$ whose codewords have
pairwise trivial intersections. -/
theorem chordalProductEnergy_pos_of_pairwise_disjoint {M T N K : ℕ} (hK : 2 ≤ K)
    {X : Fin K → finiteGrassmannian ℂ M T}
    (hdisj : ∀ i j : Fin K, i ≠ j → Disjoint (X i).toEuclidean (X j).toEuclidean) :
    0 < chordalProductEnergy N X := by
  unfold chordalProductEnergy
  have hnn : ∀ i : Fin K, 0 ≤ ∑ j ∈ Finset.univ.erase i,
      (chordalProduct (X i) (X j)) ^ (-(N : ℝ)) :=
    fun i ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (chordalProduct_nonneg (X i) (X j)) _
  let i₀ : Fin K := ⟨0, by omega⟩
  let j₀ : Fin K := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  have hterm_pos : 0 < (chordalProduct (X i₀) (X j₀)) ^ (-(N : ℝ)) :=
    Real.rpow_pos_of_pos ((chordalProduct_pos_iff (X i₀) (X j₀)).mpr (hdisj i₀ j₀ hij)) _
  have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩
  have hinner_pos : 0 < ∑ j ∈ Finset.univ.erase i₀,
      (chordalProduct (X i₀) (X j)) ^ (-(N : ℝ)) :=
    Finset.sum_pos' (fun j _ ↦ Real.rpow_nonneg (chordalProduct_nonneg (X i₀) (X j)) _)
      ⟨j₀, hj₀_mem, hterm_pos⟩
  exact Finset.sum_pos' (fun i _ ↦ hnn i) ⟨i₀, Finset.mem_univ i₀, hinner_pos⟩

/-- High-SNR union bound on the average error probability of a $K$-element Grassmannian code:
$$\frac{1}{K} \sum_{i \ne j} P_e^{\mathrm{asymp}}(X_i, X_j, \rho).$$ -/
def pepUnionBound (T M N : ℕ) (ρ : ℝ) (X : Fin K → finiteGrassmannian ℂ M T) : ℝ :=
  (1 / (K : ℝ)) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
    pepHighSnrAsymptotic T M N ρ (X i) (X j)

/-- **PEP union bound in terms of chordal product energy**:
$$\frac{1}{K} \sum_{i \ne j} P_e^{\mathrm{asymp}}(X_i, X_j, \rho) =
\frac{C}{K} \rho^{-NM} \mathcal{E}(X_1, \dots, X_K).$$ -/
theorem pepUnionBound_eq_mul_chordalProductEnergy (T M N : ℕ) (ρ : ℝ)
    (X : Fin K → finiteGrassmannian ℂ M T) :
    pepUnionBound T M N ρ X =
      (pepHighSnrConst T M N / (K : ℝ)) * ρ ^ (-(N * M : ℝ)) * chordalProductEnergy N X := by
  unfold pepUnionBound pepHighSnrAsymptotic chordalProductEnergy
  simp_rw [← Finset.mul_sum]
  ring

/-! ### 3. Unitary & Grassmannian Volume Formulas and Affine-Chart Stiefel Representatives -/

/-- Classical volume formula for the unitary group $\mathcal{U}_k$:
$$\mathrm{Vol}(\mathcal{U}_k) = \frac{(2\pi)^{k(k+1)/2}}{1!\cdots (k-1)!}.$$ -/
def unitaryVolume (k : ℕ) : ℝ :=
  (2 * Real.pi) ^ (k * (k + 1) / 2) / ∏ j ∈ Finset.range k, (j.factorial : ℝ)

theorem unitaryVolume_pos (k : ℕ) : 0 < unitaryVolume k := by
  unfold unitaryVolume
  refine div_pos (pow_pos (by positivity) _) ?_
  exact Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos j)

/-- Classical volume formula for the complex Grassmannian $\mathbb{G}r(M, \mathbb{C}^T)$:
$$\mathrm{Vol}(\mathbb{G}r(M, \mathbb{C}^T)) =
\frac{\pi^{M(T-M)} 1!\cdot 2!\cdots (M-1)!}{(T-M)!\cdot (T-M+1)!\cdots (T-1)!}.$$ -/
def grassmannianVolume (M T : ℕ) : ℝ :=
  Real.pi ^ (M * (T - M)) * (∏ j ∈ Finset.range M, (j.factorial : ℝ)) /
    (∏ j ∈ Finset.range M, ((T - 1 - j).factorial : ℝ))

theorem grassmannianVolume_def (M T : ℕ) :
    grassmannianVolume M T =
      Real.pi ^ (M * (T - M)) * (∏ j ∈ Finset.range M, (j.factorial : ℝ)) /
        (∏ j ∈ Finset.range M, ((T - 1 - j).factorial : ℝ)) := rfl

theorem grassmannianVolume_pos (M T : ℕ) : 0 < grassmannianVolume M T := by
  unfold grassmannianVolume
  refine div_pos (mul_pos (pow_pos Real.pi_pos _) ?_) ?_
  · exact Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos j)
  · exact Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)

/-- **Quotient volume identity**: for $M \le T$, the volume of $\mathbb{G}r(M, \mathbb{C}^T)$
equals
$$\frac{\mathrm{Vol}(\mathcal{U}_T)}{2^{M(T-M)} \mathrm{Vol}(\mathcal{U}_M)
\mathrm{Vol}(\mathcal{U}_{T-M})}.$$ -/
theorem grassmannianVolume_eq_unitaryVolume_quotient {M T : ℕ} (hM : M ≤ T) :
    grassmannianVolume M T =
      unitaryVolume T /
        ((2 : ℝ) ^ (M * (T - M)) * unitaryVolume M * unitaryVolume (T - M)) := by
  have hprod_split : (∏ j ∈ Finset.range T, (j.factorial : ℝ)) =
      (∏ j ∈ Finset.range (T - M), (j.factorial : ℝ)) *
        ∏ j ∈ Finset.range M, ((T - 1 - j).factorial : ℝ) := by
    have hT : T = (T - M) + M := (Nat.sub_add_cancel hM).symm
    conv_lhs => rw [hT, Finset.prod_range_add]
    congr 1
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    congr 2
    omega
  have hexp : T * (T + 1) / 2 =
      M * (T - M) + M * (M + 1) / 2 + (T - M) * (T - M + 1) / 2 := by
    have h2 : ∀ n : ℕ, 2 ∣ n * (n + 1) := fun n ↦
      even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
    obtain ⟨a, ha⟩ := h2 T
    obtain ⟨b, hb⟩ := h2 M
    obtain ⟨c, hc⟩ := h2 (T - M)
    have hT : T = M + (T - M) := (Nat.add_sub_of_le hM).symm
    have hident : T * (T + 1) =
        2 * (M * (T - M)) + M * (M + 1) + (T - M) * (T - M + 1) := by
      conv_lhs => rw [hT]
      ring
    omega
  unfold grassmannianVolume unitaryVolume
  have h1 : (∏ j ∈ Finset.range M, (j.factorial : ℝ)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos j))
  have h2 : (∏ j ∈ Finset.range (T - M), (j.factorial : ℝ)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos j))
  have h3 : (∏ j ∈ Finset.range M, ((T - 1 - j).factorial : ℝ)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [hprod_split, hexp, pow_add, pow_add, mul_pow (2 : ℝ) Real.pi (M * (T - M))]
  field_simp

/-- Row-splitting index equivalence $\mathrm{Fin}\ M \oplus \mathrm{Fin}\ (T - M) \simeq
\mathrm{Fin}\ T$ for $M \le T$. -/
def rowSplitEquiv (T M : ℕ) (hM : M ≤ T) : Fin M ⊕ Fin (T - M) ≃ Fin T :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hM))

@[simp]
theorem rowSplitEquiv_inl_val (hM : M ≤ T) (i : Fin M) :
    (rowSplitEquiv T M hM (Sum.inl i) : ℕ) = i := by
  simp [rowSplitEquiv]

@[simp]
theorem rowSplitEquiv_inr_val (hM : M ≤ T) (k : Fin (T - M)) :
    (rowSplitEquiv T M hM (Sum.inr k) : ℕ) = M + k := by
  simp [rowSplitEquiv]

/-- The unnormalized affine-chart matrix $\binom{I_M}{\tilde A} \in \mathbb{C}^{T \times M}$
for $\tilde A \in \mathbb{C}^{(T-M)\times M}$ and $M \le T$. -/
def affineChartFrameMatrix (hM : M ≤ T) (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ) :
    Matrix (Fin T) (Fin M) ℂ :=
  Matrix.of fun i j ↦
    match (rowSplitEquiv T M hM).symm i with
    | Sum.inl r => (1 : Matrix (Fin M) (Fin M) ℂ) r j
    | Sum.inr k => tildeA k j

theorem affineChartFrameMatrix_apply (hM : M ≤ T) (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ)
    (i : Fin T) (j : Fin M) :
    affineChartFrameMatrix hM tildeA i j =
      match (rowSplitEquiv T M hM).symm i with
      | Sum.inl r => (1 : Matrix (Fin M) (Fin M) ℂ) r j
      | Sum.inr k => tildeA k j := rfl

@[simp]
theorem affineChartFrameMatrix_inl (hM : M ≤ T) (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ)
    (r j : Fin M) :
    affineChartFrameMatrix hM tildeA (rowSplitEquiv T M hM (Sum.inl r)) j =
      (1 : Matrix (Fin M) (Fin M) ℂ) r j := by
  simp [affineChartFrameMatrix]

@[simp]
theorem affineChartFrameMatrix_inr (hM : M ≤ T) (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ)
    (k : Fin (T - M)) (j : Fin M) :
    affineChartFrameMatrix hM tildeA (rowSplitEquiv T M hM (Sum.inr k)) j = tildeA k j := by
  simp [affineChartFrameMatrix]

/-- Gram matrix identity
$\binom{I_M}{\tilde A}^H \binom{I_M}{\tilde A} = I_M + \tilde A^H \tilde A$. -/
@[simp]
theorem conjTranspose_mul_self_affineChartFrameMatrix (hM : M ≤ T)
    (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ) :
    (affineChartFrameMatrix hM tildeA)ᴴ * affineChartFrameMatrix hM tildeA =
      1 + tildeAᴴ * tildeA := by
  ext i j
  rw [Matrix.mul_apply, ← (rowSplitEquiv T M hM).sum_comp, Fintype.sum_sum_type, Matrix.add_apply]
  congr 1
  · simp [Matrix.one_apply, eq_comm]
  · simp [Matrix.mul_apply]

/-- For every $\tilde A \in \mathbb{C}^{(T-M)\times M}$, $I_M + \tilde A^H \tilde A$ is Hermitian
positive definite. -/
theorem posDef_one_add_conjTranspose_mul_self (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ) :
    (1 + tildeAᴴ * tildeA).PosDef :=
  Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self tildeA)

/-- The columns of `affineChartFrameMatrix hM tildeA` form a linearly independent $M$-frame in
$\mathbb{C}^T$. -/
theorem linearIndependent_col_affineChartFrameMatrix (hM : M ≤ T)
    (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ) :
    LinearIndependent ℂ fun j : Fin M ↦ (affineChartFrameMatrix hM tildeA).col j := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun hc (rowSplitEquiv T M hM (Sum.inl i))
  simpa [Matrix.col_apply, Matrix.one_apply] using hi

/-- The $M$-plane $[\binom{I_M}{\tilde A}] \in \mathbb{G}r(M, \mathbb{C}^T)$ spanned by the
columns of $\binom{I_M}{\tilde A}$. -/
def affineChartGrassmannian (hM : M ≤ T) (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ) :
    finiteGrassmannian ℂ M T :=
  frameSpan ⟨fun j ↦ (affineChartFrameMatrix hM tildeA).col j,
    linearIndependent_col_affineChartFrameMatrix hM tildeA⟩

theorem affineChartGrassmannian_def (hM : M ≤ T) (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ) :
    affineChartGrassmannian hM tildeA =
      frameSpan ⟨fun j ↦ (affineChartFrameMatrix hM tildeA).col j,
        linearIndependent_col_affineChartFrameMatrix hM tildeA⟩ := rfl

/-- Injectivity of the affine-chart parameterization: two matrices
$\tilde A_1, \tilde A_2 \in \mathbb{C}^{(T-M)\times M}$ yield the same Grassmannian subspace
$[\binom{I_M}{\tilde A_1}] = [\binom{I_M}{\tilde A_2}]$ iff $\tilde A_1 = \tilde A_2$. -/
theorem affineChartGrassmannian_injective (hM : M ≤ T) :
    Function.Injective (affineChartGrassmannian hM) := by
  intro A₁ A₂ heq
  ext r j
  have hcol_mem : (affineChartFrameMatrix hM A₁).col j ∈ (affineChartGrassmannian hM A₂).1 := by
    rw [← heq, affineChartGrassmannian, coe_frameSpan]
    exact Submodule.subset_span (Set.mem_range_self j)
  rw [affineChartGrassmannian, coe_frameSpan, Submodule.mem_span_range_iff_exists_fun] at hcol_mem
  obtain ⟨c, hc⟩ := hcol_mem
  have hc_eq : ∀ k : Fin M, c k = if k = j then 1 else 0 := by
    intro k
    have hi := congrFun hc (rowSplitEquiv T M hM (Sum.inl k))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      affineChartFrameMatrix_inl, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
    exact hi
  have hr := congrFun hc (rowSplitEquiv T M hM (Sum.inr r))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
    affineChartFrameMatrix_inr, hc_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hr
  exact hr.symm

/-- The normalized Stiefel representative
$$X(\tilde A) = \begin{pmatrix} (I_M + \tilde A^H \tilde A)^{-1/2} \\
\tilde A (I_M + \tilde A^H \tilde A)^{-1/2} \end{pmatrix}$$
of `affineChartGrassmannian hM tildeA`. -/
def stiefelChartMatrix (hM : M ≤ T) (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ) :
    Matrix (Fin T) (Fin M) ℂ :=
  affineChartFrameMatrix hM tildeA * (CFC.sqrt (1 + tildeAᴴ * tildeA))⁻¹

/-- $X(\tilde A)$ is a Stiefel matrix: $X(\tilde A)^H X(\tilde A) = I_M$. -/
theorem isStiefelMatrix_stiefelChartMatrix (hM : M ≤ T)
    (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ) :
    IsStiefelMatrix (stiefelChartMatrix hM tildeA) := by
  set S : Matrix (Fin M) (Fin M) ℂ := 1 + tildeAᴴ * tildeA
  have hS : S.PosDef := posDef_one_add_conjTranspose_mul_self tildeA
  have hsqrt_sa : (CFC.sqrt S)ᴴ = CFC.sqrt S :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
  have hinv_sa : (CFC.sqrt S)⁻¹ᴴ = (CFC.sqrt S)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hsqrt_sa]
  have hsq : CFC.sqrt S * CFC.sqrt S = S :=
    CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hunit : IsUnit (CFC.sqrt S).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (hS.isStrictlyPositive.isUnit_cfcSqrt S)
  unfold IsStiefelMatrix stiefelChartMatrix
  rw [Matrix.conjTranspose_mul, hinv_sa, Matrix.mul_assoc,
    ← Matrix.mul_assoc (affineChartFrameMatrix hM tildeA)ᴴ,
    conjTranspose_mul_self_affineChartFrameMatrix]
  change (CFC.sqrt S)⁻¹ * (S * (CFC.sqrt S)⁻¹) = 1
  calc (CFC.sqrt S)⁻¹ * (S * (CFC.sqrt S)⁻¹)
      = (CFC.sqrt S)⁻¹ * (CFC.sqrt S * (CFC.sqrt S * (CFC.sqrt S)⁻¹)) := by
        rw [← Matrix.mul_assoc (CFC.sqrt S) (CFC.sqrt S), hsq]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one, Matrix.nonsing_inv_mul _ hunit]

/-- The Stiefel representative $X(\tilde A)$ spans the same Grassmannian subspace as the
unnormalized affine-chart matrix $\binom{I_M}{\tilde A}$. -/
theorem stiefelToGrassmannian_stiefelChartMatrix (hM : M ≤ T)
    (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ) :
    stiefelToGrassmannian (stiefelChartMatrix hM tildeA)
        (isStiefelMatrix_stiefelChartMatrix hM tildeA) =
      affineChartGrassmannian hM tildeA := by
  let S : Matrix (Fin M) (Fin M) ℂ := 1 + tildeAᴴ * tildeA
  have hS : S.PosDef := posDef_one_add_conjTranspose_mul_self tildeA
  apply Subtype.ext
  rw [stiefelToGrassmannian, ofOrthonormalCols_def, affineChartGrassmannian,
    coe_frameSpan, coe_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe]
    have hcol : (stiefelChartMatrix hM tildeA).col j =
        ∑ k : Fin M, (CFC.sqrt S)⁻¹ k j • (affineChartFrameMatrix hM tildeA).col k := by
      ext i
      simp [stiefelChartMatrix, S, Matrix.col_apply, Matrix.mul_apply, mul_comm]
    change (stiefelChartMatrix hM tildeA).col j ∈ _
    rw [hcol]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe]
    have hmul : stiefelChartMatrix hM tildeA * CFC.sqrt S = affineChartFrameMatrix hM tildeA := by
      unfold stiefelChartMatrix
      rw [Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1
          (hS.isStrictlyPositive.isUnit_cfcSqrt S)),
        Matrix.mul_one]
    have hcol : (affineChartFrameMatrix hM tildeA).col j =
        ∑ k : Fin M, (CFC.sqrt S) k j • (stiefelChartMatrix hM tildeA).col k := by
      ext i
      rw [← hmul]
      simp [Matrix.col_apply, Matrix.mul_apply, mul_comm]
    change (affineChartFrameMatrix hM tildeA).col j ∈ _
    rw [hcol]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- **Affine-chart chordal product determinant formula**:
for $B_0 = \mathrm{basePlane}\ \mathbb{C}\ h_M$ and $[\binom{I_M}{\tilde A}]$,
$$\det(I_M - B_0^H X(\tilde A) X(\tilde A)^H B_0) =
\frac{\det(\tilde A^H \tilde A)}{\det(I_M + \tilde A^H \tilde A)}.$$ -/
theorem chordalProduct_basePlane_affineChartGrassmannian (hM : M ≤ T)
    (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ) :
    chordalProduct (basePlane ℂ hM) (affineChartGrassmannian hM tildeA) =
      (tildeAᴴ * tildeA).det.re / (1 + tildeAᴴ * tildeA).det.re := by
  let B₀ : Matrix (Fin T) (Fin M) ℂ := affineChartFrameMatrix hM 0
  have hB₀ : IsStiefelMatrix B₀ := by
    unfold IsStiefelMatrix B₀
    rw [conjTranspose_mul_self_affineChartFrameMatrix, Matrix.mul_zero, add_zero]
  have hB₀_span : stiefelToGrassmannian B₀ hB₀ = basePlane ℂ hM := by
    apply Subtype.ext
    rw [stiefelToGrassmannian, ofOrthonormalCols_def, coe_frameSpan,
      finiteOrthonormalFrame.coe_toFullRankFrame, coe_basePlane]
    congr 1; ext v; simp only [Set.mem_range]; refine exists_congr fun j ↦ ?_
    refine iff_of_eq (congrArg (· = v) (funext fun i ↦ ?_))
    cases h : (rowSplitEquiv T M hM).symm i with
    | inl r =>
      have hi : rowSplitEquiv T M hM (Sum.inl r) = i :=
        (congrArg (rowSplitEquiv T M hM) h).symm.trans (Equiv.apply_symm_apply _ i)
      subst hi
      simp [B₀, Matrix.col_apply, Matrix.one_apply, Pi.single_apply, Fin.ext_iff]
    | inr k =>
      have hi : rowSplitEquiv T M hM (Sum.inr k) = i :=
        (congrArg (rowSplitEquiv T M hM) h).symm.trans (Equiv.apply_symm_apply _ i)
      subst hi
      have hne : Fin.castLE hM j ≠ rowSplitEquiv T M hM (Sum.inr k) := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castLE, rowSplitEquiv_inr_val] at hval
        omega
      simp [B₀, Matrix.col_apply, Pi.single_eq_of_ne' hne]
  let u : Fin M → EuclideanSpace ℂ (Fin T) :=
    fun j ↦ WithLp.toLp 2 ((affineChartFrameMatrix hM tildeA).col j)
  have hu_mem : ∀ j, u j ∈ (affineChartGrassmannian hM tildeA).toEuclidean := by
    intro j
    rw [affineChartGrassmannian, toEuclidean_frameSpan]
    exact Submodule.subset_span (Set.mem_range_self j)
  have hfin : M = finrank ℂ (affineChartGrassmannian hM tildeA).toEuclidean :=
    (finrank_toEuclidean _).symm
  have hdet := Matrix.det_gram_starProjection_orthogonal
    (affineChartGrassmannian hM tildeA).toEuclidean (basePlane ℂ hM).toEuclidean hfin hu_mem
  have hgram_u : Matrix.gram ℂ u = 1 + tildeAᴴ * tildeA :=
    (gram_col_eq_conjTranspose_mul_self _).trans
      (conjTranspose_mul_self_affineChartFrameMatrix hM tildeA)
  have hB₀_mul : B₀ᴴ * affineChartFrameMatrix hM tildeA = 1 := by
    ext i j
    rw [Matrix.mul_apply, ← (rowSplitEquiv T M hM).sum_comp, Fintype.sum_sum_type]
    simp [B₀, Matrix.one_apply, eq_comm]
  have hgram_proj : Matrix.gram ℂ ((basePlane ℂ hM).toEuclideanᗮ.starProjection ∘ u) =
      tildeAᴴ * tildeA := by
    rw [← hB₀_span]
    have h1 := gram_starProjection_orthogonal_col_eq (affineChartFrameMatrix hM tildeA) B₀ hB₀
    have h2 : (affineChartFrameMatrix hM tildeA)ᴴ * B₀ * B₀ᴴ *
        affineChartFrameMatrix hM tildeA = 1 := by
      have hB₀' : (affineChartFrameMatrix hM tildeA)ᴴ * B₀ = 1 := by
        rw [← Matrix.conjTranspose_conjTranspose B₀, ← Matrix.conjTranspose_mul, hB₀_mul,
          Matrix.conjTranspose_one]
      rw [hB₀', Matrix.one_mul, hB₀_mul]
    rw [h1, conjTranspose_mul_self_affineChartFrameMatrix, h2, add_sub_cancel_left]
  rw [hgram_proj, hgram_u] at hdet
  have hdet' : (tildeAᴴ * tildeA).det =
      Complex.ofReal (chordalProduct (affineChartGrassmannian hM tildeA) (basePlane ℂ hM)) *
        (1 + tildeAᴴ * tildeA).det := hdet
  have hre : (tildeAᴴ * tildeA).det.re =
      chordalProduct (affineChartGrassmannian hM tildeA) (basePlane ℂ hM) *
        (1 + tildeAᴴ * tildeA).det.re := by
    rw [hdet', Complex.re_ofReal_mul]
  have hpos : 0 < (1 + tildeAᴴ * tildeA).det.re :=
    (Complex.pos_iff.mp (posDef_one_add_conjTranspose_mul_self tildeA).det_pos).1
  rw [chordalProduct_comm, hre, mul_div_cancel_right₀ _ hpos.ne']

end

end Papers.arxiv_2210_02125
