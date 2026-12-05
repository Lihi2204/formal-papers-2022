module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Jessica Claridge, "The
   Capacity of a Finite Field Matrix Channel", arXiv:2210.14100,
   https://arxiv.org/abs/2210.14100, DOI: https://doi.org/10.1109/tit.2025.3536077. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14100.GaussianBinomial

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Matrix Row Spaces, General-Linear Orbits, and Rank-$k$ Matrix Enumeration

This module formalizes matrix row spaces, left and two-sided general-linear orbit characterizations
of row space and matrix rank, and the exact enumeration, two-sided finite-$q$ bounds, and large-$q$
logarithmic asymptotics of $n \times m$ matrices of rank $k$ over $\mathbb{F}_q$ from Simon R.
Blackburn and Jessica Claridge, *The Capacity of a Finite Field Matrix Channel*
(`arXiv:2210.14100`).

## Main declarations

- `glToRowLinearEquiv`, `glToRowLinearEquiv_apply`, `glToRowLinearEquiv_toLinearMap`,
  `glToRowLinearEquiv_symm`, `glOfRowLinearEquiv`, `vecMul_glOfRowLinearEquiv`,
  `vecMulLinear_glOfRowLinearEquiv`, `glToRowLinearEquiv_glOfRowLinearEquiv`: correspondence
  between $\mathrm{GL}_m(R)$ and row-space linear equivalences $(m \to R) \simeq_R (m \to R)$.
- `rowSpace`, `rowSpace_def`, `mem_rowSpace_iff`, `row_mem_rowSpace`, `rowSpace_eq_span_row`,
  `rowSpace_zero`, `rowSpace_neg`, `finrank_rowSpace`, `rowSpace_mul`, `rowSpace_mul_le`,
  `rowSpace_add_le`, `rowSpace_gl_mul`, `rowSpace_mul_gl`, `sup_rowSpace_add_right`,
  `sup_rowSpace_gl_mul_add`: row-space calculus under matrix multiplication, addition, and
  invertible row/column operations.
- `rowSpace_eq_iff_exists_gl_mul`, `rank_eq_iff_exists_gl_mul_gl`: left $\mathrm{GL}_n(F)$-orbit
  characterization of row space and two-sided $\mathrm{GL}_n(F) \times \mathrm{GL}_m(F)$-orbit
  characterization of matrix rank.
- `natCard_matrix_rowSpace_eq`, `card_matrix_rowSpace_eq`, `rankMatrixCount`,
  `rankMatrixCount_def`, `card_subtype_matrix_rank_eq`, `rankMatrixCount_eq`,
  `rankMatrixCount_pos`, `nonempty_matrix_rank_eq`, `div_four_lt_rankMatrixCount`,
  `rankMatrixCount_lt_four_mul_pow`, `sub_logb_four_lt_logb_rankMatrixCount`,
  `sub_logb_four_le_logb_rankMatrixCount`, `logb_rankMatrixCount_lt_add_logb_four`,
  `logb_rankMatrixCount_le_add_logb_four`, `tendsto_logb_rankMatrixCount_primePow`: exact count,
  finite-$q$ two-sided bounds, and base-$q$ logarithmic asymptotics for rank-$k$ matrices.

## Source correspondence

- `main.tex`:
  - : `rowSpace`, `rowSpace_eq_iff_exists_gl_mul`,
    `rank_eq_iff_exists_gl_mul_gl`.
  - : `natCard_matrix_rowSpace_eq`, `card_matrix_rowSpace_eq`,
    `rankMatrixCount`, `rankMatrixCount_eq`, `div_four_lt_rankMatrixCount`,
    `rankMatrixCount_lt_four_mul_pow`, `sub_logb_four_le_logb_rankMatrixCount`,
    `logb_rankMatrixCount_le_add_logb_four`, `tendsto_logb_rankMatrixCount_primePow`.
-/

public section

namespace Papers.arxiv_2210_14100

open Filter Topology
open scoped BigOperators Matrix

/-! ### 1. General-Linear Row-Equivalence API -/

section GeneralLinearRowEquiv

/-- Right multiplication $v \mapsto v \cdot B$ by an invertible matrix $B \in \mathrm{GL}_m(R)$
realized as an $R$-linear equivalence $(m \to R) \simeq_R (m \to R)$. -/
def glToRowLinearEquiv {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix.GeneralLinearGroup m R) : (m → R) ≃ₗ[R] (m → R) :=
  { Matrix.vecMulLinear (B : Matrix m m R) with
    invFun := Matrix.vecMulLinear (↑B⁻¹ : Matrix m m R)
    left_inv := fun v ↦ by simp [Matrix.vecMul_vecMul]
    right_inv := fun v ↦ by simp [Matrix.vecMul_vecMul] }

/-- Pointwise evaluation of `glToRowLinearEquiv`. -/
@[simp, grind =]
theorem glToRowLinearEquiv_apply {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix.GeneralLinearGroup m R) (v : m → R) :
    glToRowLinearEquiv B v = v ᵥ* (B : Matrix m m R) := by rfl

/-- Underlying linear map of `glToRowLinearEquiv`. -/
@[simp]
theorem glToRowLinearEquiv_toLinearMap {R : Type*} [CommRing R] {m : Type*}
    [Fintype m] [DecidableEq m] (B : Matrix.GeneralLinearGroup m R) :
    (glToRowLinearEquiv B).toLinearMap = Matrix.vecMulLinear (B : Matrix m m R) := by rfl

/-- Symmetry of `glToRowLinearEquiv` corresponds to group inversion. -/
@[simp, grind =]
theorem glToRowLinearEquiv_symm {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix.GeneralLinearGroup m R) :
    (glToRowLinearEquiv B).symm = glToRowLinearEquiv B⁻¹ := by rfl

private lemma vecMul_of_single {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]
    (f : (m → R) →ₗ[R] (m → R)) (v : m → R) :
    v ᵥ* Matrix.of (fun i j ↦ f (Pi.single i 1) j) = f v := by
  have hv : v = ∑ i : m, v i • Pi.single i (1 : R) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  ext j; conv_rhs => rw [hv, map_sum]
  simp [Finset.sum_apply, Matrix.vecMul, dotProduct]

private lemma mul_of_single {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]
    (f g : (m → R) →ₗ[R] (m → R)) :
    Matrix.of (fun i j ↦ f (Pi.single i 1) j) * Matrix.of (fun i j ↦ g (Pi.single i 1) j) =
      Matrix.of fun i j ↦ g (f (Pi.single i 1)) j := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using
    congrFun (vecMul_of_single g (f (Pi.single i 1))) j

/-- Inverse construction building $B \in \mathrm{GL}_m(R)$ whose right row action $v \mapsto v B$
realizes a given $R$-linear equivalence $e : (m \to R) \simeq_R (m \to R)$. -/
def glOfRowLinearEquiv {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]
    (e : (m → R) ≃ₗ[R] (m → R)) : Matrix.GeneralLinearGroup m R where
  val := Matrix.of fun i j ↦ e.toLinearMap (Pi.single i 1) j
  inv := Matrix.of fun i j ↦ e.symm.toLinearMap (Pi.single i 1) j
  val_inv := by
    rw [mul_of_single]
    ext i j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  inv_val := by
    rw [mul_of_single]
    ext i j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- Right row multiplication by `glOfRowLinearEquiv e` evaluates `e`. -/
@[simp, grind =]
theorem vecMul_glOfRowLinearEquiv {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]
    (e : (m → R) ≃ₗ[R] (m → R)) (v : m → R) :
    v ᵥ* (glOfRowLinearEquiv e : Matrix m m R) = e v :=
  vecMul_of_single e.toLinearMap v

/-- `Matrix.vecMulLinear` of `glOfRowLinearEquiv e` equals `e.toLinearMap`. -/
@[simp]
theorem vecMulLinear_glOfRowLinearEquiv {R : Type*} [CommRing R] {m : Type*}
    [Fintype m] [DecidableEq m] (e : (m → R) ≃ₗ[R] (m → R)) :
    Matrix.vecMulLinear (glOfRowLinearEquiv e : Matrix m m R) = e.toLinearMap :=
  LinearMap.ext fun v ↦ vecMul_glOfRowLinearEquiv e v

/-- `glToRowLinearEquiv` is a left inverse to `glOfRowLinearEquiv`. -/
@[simp]
theorem glToRowLinearEquiv_glOfRowLinearEquiv {R : Type*} [CommRing R] {m : Type*}
    [Fintype m] [DecidableEq m] (e : (m → R) ≃ₗ[R] (m → R)) :
    glToRowLinearEquiv (glOfRowLinearEquiv e) = e :=
  LinearEquiv.ext fun v ↦ vecMul_glOfRowLinearEquiv e v

end GeneralLinearRowEquiv

/-! ### 2. Row Space and GL-Orbit Characterizations -/

section RowSpace

/-- The row space of a matrix $M \in M_{n \times m}(R)$, defined as the range of the linear map
$v \mapsto v \cdot M$ (`Matrix.vecMulLinear`). -/
def rowSpace {R : Type*} [CommRing R] {n m : Type*} [Fintype n] (M : Matrix n m R) :
    Submodule R (m → R) :=
  LinearMap.range M.vecMulLinear

/-- Definitional unfolding of `rowSpace`. -/
theorem rowSpace_def {R : Type*} [CommRing R] {n m : Type*} [Fintype n] (M : Matrix n m R) :
    rowSpace M = LinearMap.range M.vecMulLinear := by rfl

/-- Membership characterization for `rowSpace`. -/
@[simp, grind =]
theorem mem_rowSpace_iff {R : Type*} [CommRing R] {n m : Type*} [Fintype n]
    {M : Matrix n m R} {w : m → R} :
    w ∈ rowSpace M ↔ ∃ v : n → R, v ᵥ* M = w := by rfl

private lemma piSingle_one_vecMul {R : Type*} [CommRing R] {n m : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n m R) (i : n) : Pi.single i (1 : R) ᵥ* M = M.row i := by
  ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.row_apply]

/-- Every row of $M$ belongs to `rowSpace M`. -/
theorem row_mem_rowSpace {R : Type*} [CommRing R] {n m : Type*} [Fintype n]
    (M : Matrix n m R) (i : n) : M.row i ∈ rowSpace M := by
  classical exact ⟨Pi.single i 1, piSingle_one_vecMul M i⟩

/-- The row space of $M$ equals the $R$-span of the rows of $M$. -/
theorem rowSpace_eq_span_row {R : Type*} [CommRing R] {n m : Type*} [Fintype n]
    (M : Matrix n m R) : rowSpace M = Submodule.span R (Set.range M.row) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.range_subset_iff.mpr (row_mem_rowSpace M)))
  rintro w ⟨v, rfl⟩
  have hv : v ᵥ* M = ∑ i : n, v i • M.row i := by
    ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row_apply]
  change v ᵥ* M ∈ Submodule.span R (Set.range M.row)
  rw [hv]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

/-- The row space of the zero matrix is $\bot$. -/
@[simp, grind =]
theorem rowSpace_zero {R : Type*} [CommRing R] {n m : Type*} [Fintype n] :
    rowSpace (0 : Matrix n m R) = ⊥ := by ext w; simp [mem_rowSpace_iff, eq_comm]

/-- Negating a matrix preserves its row space. -/
@[simp, grind =]
theorem rowSpace_neg {R : Type*} [CommRing R] {n m : Type*} [Fintype n] (M : Matrix n m R) :
    rowSpace (-M) = rowSpace M := by
  ext w; simp only [mem_rowSpace_iff, Matrix.vecMul_neg, ← Matrix.neg_vecMul]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨-v, hv⟩, fun ⟨v, hv⟩ ↦ ⟨-v, by simpa using hv⟩⟩

/-- Over a field, the dimension of `rowSpace M` equals `M.rank`. -/
@[simp]
theorem finrank_rowSpace {F : Type*} [Field F] {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m F) : Module.finrank F (rowSpace M) = M.rank := by
  rw [rowSpace_eq_span_row, ← Matrix.rank_eq_finrank_span_row]

/-- Right multiplication transforms the row space via `Matrix.vecMulLinear`:
$\mathrm{rowSpace}(M B) = (\mathrm{rowSpace}(M)).\mathrm{map}(B.\mathrm{vecMulLinear})$. -/
theorem rowSpace_mul {R : Type*} [CommRing R] {n m l : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m R) (B : Matrix m l R) :
    rowSpace (M * B) = (rowSpace M).map (Matrix.vecMulLinear B) := by
  have hcomp : (M * B).vecMulLinear = (Matrix.vecMulLinear B).comp M.vecMulLinear :=
    LinearMap.ext fun v ↦ (Matrix.vecMul_vecMul v M B).symm
  rw [rowSpace_def, rowSpace_def, hcomp, LinearMap.range_comp]

/-- Left multiplication shrinks the row space: $\mathrm{rowSpace}(A M) \le \mathrm{rowSpace}(M)$. -/
theorem rowSpace_mul_le {R : Type*} [CommRing R] {l n m : Type*} [Fintype l] [Fintype n]
    (A : Matrix l n R) (M : Matrix n m R) : rowSpace (A * M) ≤ rowSpace M := by
  rw [rowSpace_mul]; exact LinearMap.map_le_range

/-- Subadditivity of row spaces:
$\mathrm{rowSpace}(X + W) \le \mathrm{rowSpace}(X) \sqcup \mathrm{rowSpace}(W)$. -/
theorem rowSpace_add_le {R : Type*} [CommRing R] {n m : Type*} [Fintype n] (X W : Matrix n m R) :
    rowSpace (X + W) ≤ rowSpace X ⊔ rowSpace W := by
  rintro u ⟨v, rfl⟩
  change v ᵥ* (X + W) ∈ rowSpace X ⊔ rowSpace W
  rw [Matrix.vecMul_add]; exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩

/-- Left multiplication by an invertible matrix preserves the row space. -/
@[simp, grind =]
theorem rowSpace_gl_mul {R : Type*} [CommRing R] {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.GeneralLinearGroup n R) (M : Matrix n m R) :
    rowSpace ((A : Matrix n n R) * M) = rowSpace M := by
  refine le_antisymm (rowSpace_mul_le _ M) ?_
  conv_lhs => rw [show M = (↑A⁻¹ : Matrix n n R) * ((A : Matrix n n R) * M) by
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]]
  exact rowSpace_mul_le _ _

/-- Right multiplication by an invertible matrix $B \in \mathrm{GL}_m(R)$ maps the row space by the
linear equivalence `Matrix.vecMulLinear B`. -/
theorem rowSpace_mul_gl {R : Type*} [CommRing R] {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (M : Matrix n m R) (B : Matrix.GeneralLinearGroup m R) :
    rowSpace (M * (B : Matrix m m R)) =
      (rowSpace M).map (Matrix.vecMulLinear (B : Matrix m m R)) :=
  rowSpace_mul M (B : Matrix m m R)

/-- Sum of row spaces with a translated matrix:
$\mathrm{rowSpace}(X) \sqcup \mathrm{rowSpace}(X + W) =
\mathrm{rowSpace}(X) \sqcup \mathrm{rowSpace}(W)$. -/
@[simp]
theorem sup_rowSpace_add_right {R : Type*} [CommRing R] {n m : Type*} [Fintype n]
    (X W : Matrix n m R) : rowSpace X ⊔ rowSpace (X + W) = rowSpace X ⊔ rowSpace W := by
  refine le_antisymm (sup_le le_sup_left (rowSpace_add_le X W)) (sup_le le_sup_left ?_)
  conv_lhs => rw [show W = -X + (X + W) by abel]
  exact (rowSpace_add_le (-X) (X + W)).trans (by rw [rowSpace_neg])

/-- Channel row-space invariance identity: for every $A \in \mathrm{GL}_n(R)$ and matrices $X, W$,
$\mathrm{rowSpace}(X) \sqcup \mathrm{rowSpace}(A(X + W)) =
\mathrm{rowSpace}(X) \sqcup \mathrm{rowSpace}(W)$. -/
theorem sup_rowSpace_gl_mul_add {R : Type*} [CommRing R] {n m : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix.GeneralLinearGroup n R) (X W : Matrix n m R) :
    rowSpace X ⊔ rowSpace ((A : Matrix n n R) * (X + W)) = rowSpace X ⊔ rowSpace W := by
  rw [rowSpace_gl_mul, sup_rowSpace_add_right]

private noncomputable def complRangeEquiv {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (f : V →ₗ[F] W) {C : Submodule F V} (hC : IsCompl (LinearMap.ker f) C) :
    C ≃ₗ[F] LinearMap.range f :=
  LinearEquiv.ofBijective (f.rangeRestrict.comp C.subtype) ⟨fun x y hxy ↦ by
    have hker : x.1 - y.1 ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
    have hsub : x.1 - y.1 ∈ LinearMap.ker f ⊓ C := ⟨hker, C.sub_mem x.2 y.2⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hsub; exact Subtype.ext hsub, by
    rintro ⟨_, v, rfl⟩
    have hv_mem : v ∈ LinearMap.ker f ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨k, hk, c, hc, hkc⟩ := Submodule.mem_sup.mp hv_mem
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    change f c = f v; rw [← hkc, map_add, LinearMap.mem_ker.mp hk, zero_add]⟩

/-- Two $n \times m$ matrices over a field $F$ have the same row space if and only if they lie in
the same left $\mathrm{GL}_n(F)$-orbit:
$\mathrm{rowSpace}(M_1) = \mathrm{rowSpace}(M_2) \iff \exists A \in \mathrm{GL}_n(F),\, A M_1 =
M_2$. -/
theorem rowSpace_eq_iff_exists_gl_mul {F : Type*} [Field F] {n m : Type*}
    [Fintype n] [DecidableEq n] {M₁ M₂ : Matrix n m F} :
    rowSpace M₁ = rowSpace M₂ ↔
      ∃ A : Matrix.GeneralLinearGroup n F, (A : Matrix n n F) * M₁ = M₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨A, hA⟩ ↦ hA ▸ (rowSpace_gl_mul A M₁).symm⟩
  set f₁ := M₁.vecMulLinear; set f₂ := M₂.vecMulLinear
  have hrange : LinearMap.range f₁ = LinearMap.range f₂ := h
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl (LinearMap.ker f₁)
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl (LinearMap.ker f₂)
  let φ₁ := complRangeEquiv f₁ hC₁; let φ₂ := complRangeEquiv f₂ hC₂
  let ψ : C₂ ≃ₗ[F] C₁ := (φ₂.trans (LinearEquiv.ofEq _ _ hrange.symm)).trans φ₁.symm
  have hψ : ∀ c : C₂, f₁ (ψ c).1 = f₂ c.1 := fun c ↦ by
    have h2 : φ₁ (ψ c) = LinearEquiv.ofEq _ _ hrange.symm (φ₂ c) := by simp [ψ]
    exact congrArg Subtype.val h2
  have hker_dim : Module.finrank F (LinearMap.ker f₂) = Module.finrank F (LinearMap.ker f₁) := by
    have hrn₁ := LinearMap.finrank_range_add_finrank_ker f₁
    have hrn₂ := LinearMap.finrank_range_add_finrank_ker f₂
    rw [hrange] at hrn₁; omega
  let κ := LinearEquiv.ofFinrankEq (LinearMap.ker f₂) (LinearMap.ker f₁) hker_dim
  let p₁ := Submodule.prodEquivOfIsCompl _ _ hC₁; let p₂ := Submodule.prodEquivOfIsCompl _ _ hC₂
  let e : (n → F) ≃ₗ[F] (n → F) := p₂.symm.trans ((κ.prodCongr ψ).trans p₁)
  have he : ∀ v : n → F, f₁ (e v) = f₂ v := fun v ↦ by
    set xc := p₂.symm v
    have hxc : xc.1.1 + xc.2.1 = v := p₂.apply_symm_apply v
    have hev : e v = (κ xc.1).1 + (ψ xc.2).1 := rfl
    rw [hev, ← hxc, map_add, map_add, LinearMap.mem_ker.mp (κ xc.1).2,
      LinearMap.mem_ker.mp xc.1.2, hψ xc.2]
  refine ⟨glOfRowLinearEquiv e, ?_⟩
  ext i j
  have h1 := piSingle_one_vecMul ((glOfRowLinearEquiv e : Matrix n n F) * M₁) i
  have h2 := piSingle_one_vecMul M₂ i
  rw [← Matrix.vecMul_vecMul, vecMul_glOfRowLinearEquiv] at h1
  simpa [Matrix.row_apply] using congrFun (h1.symm.trans ((he (Pi.single i 1)).trans h2)) j

/-- Two $n \times m$ matrices over a field $F$ have the same rank if and only if they are
$\mathrm{GL}_n(F) \times \mathrm{GL}_m(F)$-equivalent:
$M_1.\mathrm{rank} = M_2.\mathrm{rank} \iff \exists P \in \mathrm{GL}_n(F),\,
Q \in \mathrm{GL}_m(F),\, P M_1 Q = M_2$. -/
theorem rank_eq_iff_exists_gl_mul_gl {F : Type*} [Field F] {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {M₁ M₂ : Matrix n m F} :
    M₁.rank = M₂.rank ↔
      ∃ (P : Matrix.GeneralLinearGroup n F) (Q : Matrix.GeneralLinearGroup m F),
        (P : Matrix n n F) * M₁ * (Q : Matrix m m F) = M₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hdim : Module.finrank F (rowSpace M₁) = Module.finrank F (rowSpace M₂) := by simp [h]
    obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl (rowSpace M₁)
    obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl (rowSpace M₂)
    have hCdim : Module.finrank F C₁ = Module.finrank F C₂ := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hC₁
      have h2 := Submodule.finrank_add_eq_of_isCompl hC₂; omega
    let φ := LinearEquiv.ofFinrankEq (rowSpace M₁) (rowSpace M₂) hdim
    let ψ := LinearEquiv.ofFinrankEq C₁ C₂ hCdim
    let p₁ := Submodule.prodEquivOfIsCompl _ _ hC₁; let p₂ := Submodule.prodEquivOfIsCompl _ _ hC₂
    let e : (m → F) ≃ₗ[F] (m → F) := p₁.symm.trans ((φ.prodCongr ψ).trans p₂)
    have hmap : (rowSpace M₁).map e.toLinearMap = rowSpace M₂ := by
      ext w; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      refine ⟨?_, fun hw ↦ ⟨(φ.symm ⟨w, hw⟩).1, (φ.symm ⟨w, hw⟩).2, ?_⟩⟩
      · rintro ⟨u, hu, rfl⟩
        have hp₁ : p₁.symm u = (⟨u, hu⟩, 0) :=
          p₁.injective (by rw [p₁.apply_symm_apply]; exact (add_zero u).symm)
        change p₂ ((φ.prodCongr ψ) (p₁.symm u)) ∈ rowSpace M₂; rw [hp₁]; simp [p₂]
      · have hp₁ : p₁.symm (φ.symm ⟨w, hw⟩).1 = (φ.symm ⟨w, hw⟩, 0) :=
          p₁.injective (by rw [p₁.apply_symm_apply]; exact (add_zero _).symm)
        change p₂ ((φ.prodCongr ψ) (p₁.symm (φ.symm ⟨w, hw⟩).1)) = w; rw [hp₁]; simp [p₂]
    let Q := glOfRowLinearEquiv e
    have hrow : rowSpace (M₁ * (Q : Matrix m m F)) = rowSpace M₂ := by
      rw [rowSpace_mul_gl, vecMulLinear_glOfRowLinearEquiv, hmap]
    obtain ⟨P, hP⟩ := rowSpace_eq_iff_exists_gl_mul.mp hrow
    exact ⟨P, Q, by rw [Matrix.mul_assoc, hP]⟩
  · rintro ⟨P, Q, rfl⟩
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)]

/-- Exact `Nat.card` of $n \times m$ matrices over a finite field $F$ having a prescribed
$k$-dimensional row space $U \le F^m$ (for $k \le n$):
$|\{M \in M_{n \times m}(F) \mid \mathrm{rowSpace}(M) = U\}| =
\prod_{i=0}^{k-1} (|F|^n - |F|^i)$. -/
theorem natCard_matrix_rowSpace_eq {F : Type*} [Field F] [Fintype F] {n m k : ℕ}
    {U : Submodule F (Fin m → F)} (hU : Module.finrank F U = k) (hk : k ≤ n) :
    Nat.card {M : Matrix (Fin n) (Fin m) F // rowSpace M = U} =
      ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i) := by
  let e : U ≃ₗ[F] (Fin k → F) :=
    LinearEquiv.ofFinrankEq U (Fin k → F) (by rw [hU, Module.finrank_fin_fun])
  let ι : (Fin k → F) →ₗ[F] (Fin m → F) := U.subtype.comp e.symm.toLinearMap
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp e.symm.injective
  have hι_range : LinearMap.range ι = U := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  let liftMat : Matrix (Fin n) (Fin k) F → Matrix (Fin n) (Fin m) F :=
    fun B ↦ Matrix.of fun i ↦ ι (B i)
  have hlift_vecMul : ∀ B, (liftMat B).vecMulLinear = ι.comp B.vecMulLinear := fun B ↦ by
    refine LinearMap.ext fun v ↦ ?_
    have hv : v ᵥ* liftMat B = ∑ i : Fin n, v i • ι (B i) := by
      ext j; simp [liftMat, Matrix.vecMul, dotProduct, Finset.sum_apply]
    have hvB : v ᵥ* B = ∑ i : Fin n, v i • B i := by
      ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    change v ᵥ* liftMat B = ι (v ᵥ* B); rw [hv, hvB, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul ι (v i) (B i)).symm
  have hlift_rank : ∀ B, rowSpace (liftMat B) = U ↔ B.rank = k := fun B ↦ by
    rw [rowSpace_def, hlift_vecMul B, LinearMap.range_comp, ← rowSpace_def]
    conv_lhs =>
      rw [show U = (⊤ : Submodule F (Fin k → F)).map ι by rw [Submodule.map_top, hι_range]]
    rw [(Submodule.map_injective_of_injective hι_inj).eq_iff, Submodule.eq_top_iff_finrank_eq,
      finrank_rowSpace, Module.finrank_fin_fun]
  let eqv₁ : {M : Matrix (Fin n) (Fin m) F // rowSpace M = U} ≃
      {B : Matrix (Fin n) (Fin k) F // B.rank = k} :=
    { toFun := fun ⟨M, hM⟩ ↦ ⟨Matrix.of fun i ↦ e ⟨M i, hM ▸ row_mem_rowSpace M i⟩, by
        have hMB : liftMat (Matrix.of fun i ↦ e ⟨M i, hM ▸ row_mem_rowSpace M i⟩) = M := by
          ext i j; change (U.subtype (e.symm (e ⟨M i, _⟩))) j = M i j; simp
        exact (hlift_rank _).mp (hMB.symm ▸ hM)⟩
      invFun := fun ⟨B, hB⟩ ↦ ⟨liftMat B, (hlift_rank B).mpr hB⟩
      left_inv := fun ⟨M, _⟩ ↦ Subtype.ext (by
        ext i j; change (U.subtype (e.symm (e ⟨M i, _⟩))) j = M i j; simp)
      right_inv := fun ⟨B, _⟩ ↦ Subtype.ext (by
        ext i j; change e ⟨U.subtype (e.symm (B i)), _⟩ j = B i j; simp) }
  let eqv₂ : {B : Matrix (Fin n) (Fin k) F // B.rank = k} ≃
      {C : Matrix (Fin k) (Fin n) F // C.rank = k} :=
    { toFun := fun ⟨B, hB⟩ ↦ ⟨Bᵀ, by rw [Matrix.rank_transpose, hB]⟩
      invFun := fun ⟨C, hC⟩ ↦ ⟨Cᵀ, by rw [Matrix.rank_transpose, hC]⟩
      left_inv := fun ⟨B, _⟩ ↦ Subtype.ext (Matrix.transpose_transpose B)
      right_inv := fun ⟨C, _⟩ ↦ Subtype.ext (Matrix.transpose_transpose C) }
  let eqv₃ : {C : Matrix (Fin k) (Fin n) F // C.rank = k} ≃
      {s : Fin k → (Fin n → F) // LinearIndependent F s} :=
    { toFun := fun ⟨C, hC⟩ ↦ ⟨C.row, by
        rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
          ← Matrix.rank_eq_finrank_span_row, hC]⟩
      invFun := fun ⟨s, hs⟩ ↦ ⟨Matrix.of s, by
        have hrow : (Matrix.of s).row = s := rfl
        rw [Matrix.rank_eq_finrank_span_row, hrow, ← Set.finrank,
          ← linearIndependent_iff_card_eq_finrank_span.mp hs, Fintype.card_fin]⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl }
  have hk_fin : k ≤ Module.finrank F (Fin n → F) := by rwa [Module.finrank_fin_fun]
  rw [Nat.card_congr ((eqv₁.trans eqv₂).trans eqv₃), card_linearIndependent hk_fin,
    Module.finrank_fin_fun]
  exact Fin.prod_univ_eq_prod_range (fun i ↦ Fintype.card F ^ n - Fintype.card F ^ i) k

/-- Exact `Fintype.card` of $n \times m$ matrices over a finite field $F$ having a prescribed
$k$-dimensional row space $U \le F^m$ (for $k \le n$). -/
theorem card_matrix_rowSpace_eq {F : Type*} [Field F] [Fintype F] {n m k : ℕ}
    {U : Submodule F (Fin m → F)} [Fintype {M : Matrix (Fin n) (Fin m) F // rowSpace M = U}]
    (hU : Module.finrank F U = k) (hk : k ≤ n) :
    Fintype.card {M : Matrix (Fin n) (Fin m) F // rowSpace M = U} =
      ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i) := by
  rw [← Nat.card_eq_fintype_card, natCard_matrix_rowSpace_eq hU hk]

end RowSpace

/-! ### 3. Rank-$k$ Matrix Enumeration, Two-Sided Bounds, and Asymptotics -/

section RankMatrixEnumeration

private lemma one_sub_inv_pow_pos_of_pos {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 0 < m) :
    0 < 1 - q⁻¹ ^ m :=
  sub_pos.mpr (pow_lt_one₀ (inv_pos.mpr (zero_lt_one.trans hq)).le
    (inv_lt_one_of_one_lt₀ hq) hm.ne')

private lemma cast_prod_pow_sub_pow_eq {q a b : ℕ} (hq1 : 1 < q) (hb : b ≤ a) :
    ∏ i ∈ Finset.range b, ((q ^ a - q ^ i : ℕ) : ℝ) =
      ((q : ℝ) ^ a) ^ b * ∏ i ∈ Finset.range b, (1 - (q : ℝ)⁻¹ ^ (a - i)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (zero_lt_one.trans hq1)
  have hfac : ∀ i ∈ Finset.range b,
      ((q ^ a - q ^ i : ℕ) : ℝ) = (q : ℝ) ^ a * (1 - (q : ℝ)⁻¹ ^ (a - i)) := fun i hi ↦ by
    have hib : i < b := Finset.mem_range.mp hi
    have hpow_a : (q : ℝ) ^ a = (q : ℝ) ^ i * (q : ℝ) ^ (a - i) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq1.le (by omega)), Nat.cast_pow, Nat.cast_pow,
      mul_sub, mul_one]
    congr 1
    rw [hpow_a, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow, mul_one]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

private lemma tendsto_logb_const_atTop (c : ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ Real.logb q c) Filter.atTop (nhds 0) := by
  have hmul : Filter.Tendsto (fun q : ℝ ↦ Real.log c * (Real.log q)⁻¹) Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)
  exact hmul.congr fun q ↦ by rw [Real.logb, div_eq_mul_inv]

/-- Scoped `Fintype` structure on `{U : Submodule F (Fin m → F) // Module.finrank F U = d}` over
a finite field $F$. -/
noncomputable scoped instance instFintypeSubmoduleFinrank {F : Type*} [Field F] [Fintype F]
    {m d : ℕ} : Fintype {U : Submodule F (Fin m → F) // Module.finrank F U = d} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Scoped `Fintype` structure on `{M : Matrix (Fin n) (Fin m) F // M.rank = k}` over a finite
field $F$. -/
noncomputable scoped instance instFintypeMatrixRankSubtype {F : Type*} [Field F] [Fintype F]
    {n m k : ℕ} : Fintype {M : Matrix (Fin n) (Fin m) F // M.rank = k} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Number of $n \times m$ matrices over a field $F$ having rank exactly $k$. -/
noncomputable def rankMatrixCount (F : Type*) [Field F] (n m k : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin n) (Fin m) F // M.rank = k}

/-- Definitional unfolding of `rankMatrixCount`. -/
theorem rankMatrixCount_def (F : Type*) [Field F] (n m k : ℕ) :
    rankMatrixCount F n m k = Nat.card {M : Matrix (Fin n) (Fin m) F // M.rank = k} := by rfl

/-- Compatibility of `rankMatrixCount` with `Fintype.card` on `{M // M.rank = k}`. -/
@[scoped simp]
theorem card_subtype_matrix_rank_eq (F : Type*) [Field F] (n m k : ℕ)
    [Fintype {M : Matrix (Fin n) (Fin m) F // M.rank = k}] :
    Fintype.card {M : Matrix (Fin n) (Fin m) F // M.rank = k} = rankMatrixCount F n m k :=
  Nat.card_eq_fintype_card.symm

/-- Exact closed-form count of $n \times m$ matrices of rank $k$ over a finite field $F$:
$\mathrm{rankMatrixCount}(F, n, m, k) = \binom{m}{k}_{|F|} \prod_{i=0}^{k-1} (|F|^n - |F|^i)$. -/
theorem rankMatrixCount_eq (F : Type*) [Field F] [Fintype F] (n m k : ℕ) :
    rankMatrixCount F n m k =
      qBinom (Fintype.card F) m k *
        ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i) := by
  classical
  rw [rankMatrixCount_def]
  rcases le_or_gt k n with hkn | hnk
  · let eqv : {M : Matrix (Fin n) (Fin m) F // M.rank = k} ≃
        Σ U : {U : Submodule F (Fin m → F) // Module.finrank F U = k},
          {M : Matrix (Fin n) (Fin m) F // rowSpace M = U.1} :=
      { toFun := fun ⟨M, hM⟩ ↦ ⟨⟨rowSpace M, by rw [finrank_rowSpace, hM]⟩, ⟨M, rfl⟩⟩
        invFun := fun ⟨U, ⟨M, hM⟩⟩ ↦ ⟨M, by rw [← finrank_rowSpace, hM, U.2]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨U, hU⟩, ⟨M, hM⟩⟩ ↦ by dsimp only at hM ⊢; subst hM; rfl }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ U : {U : Submodule F (Fin m → F) // Module.finrank F U = k},
        Fintype.card {M : Matrix (Fin n) (Fin m) F // rowSpace M = U.1} =
          ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i) :=
      fun U ↦ card_matrix_rowSpace_eq U.2 hkn
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      Submodule.natCard_finrank_eq, Nat.card_eq_fintype_card, Module.finrank_fin_fun]
  · have hemp : IsEmpty {M : Matrix (Fin n) (Fin m) F // M.rank = k} :=
      ⟨fun ⟨M, hM⟩ ↦ by have := M.rank_le_height; omega⟩
    have hprod0 := Finset.prod_eq_zero (f := fun i ↦ Fintype.card F ^ n - Fintype.card F ^ i)
      (Finset.mem_range.mpr hnk) (Nat.sub_self _)
    rw [Nat.card_of_isEmpty, hprod0, mul_zero]

/-- Whenever $k \le \min\{n, m\}$, `rankMatrixCount F n m k` is strictly positive. -/
theorem rankMatrixCount_pos {F : Type*} [Field F] [Finite F] {n m k : ℕ} (hk : k ≤ min n m) :
    0 < rankMatrixCount F n m k := by
  let _ : Fintype F := Fintype.ofFinite F
  have hkn : k ≤ n := hk.trans (Nat.min_le_left n m)
  rw [rankMatrixCount_eq]
  refine Nat.mul_pos (Nat.qBinom_pos _ (hk.trans (Nat.min_le_right n m)))
    (Finset.prod_pos fun i hi ↦ ?_)
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right Fintype.one_lt_card
    (by have := Finset.mem_range.mp hi; omega))

/-- Over any field $F$, whenever $k \le \min\{n, m\}$, there exists an $n \times m$ matrix over $F$
of rank $k$. -/
theorem nonempty_matrix_rank_eq {F : Type*} [Field F] {n m k : ℕ} (hk : k ≤ min n m) :
    Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := by
  have hkn : k ≤ n := hk.trans (Nat.min_le_left n m)
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  let L : Matrix (Fin n) (Fin k) F := Matrix.of fun i r ↦ if (i : ℕ) = (r : ℕ) then 1 else 0
  let R : Matrix (Fin k) (Fin m) F := Matrix.of fun r j ↦ if (r : ℕ) = (j : ℕ) then 1 else 0
  refine ⟨⟨L * R, le_antisymm ?_ ?_⟩⟩
  · exact (Matrix.rank_mul_le_left L R).trans L.rank_le_width
  · have hsub :
        (L * R).submatrix (Fin.castLE hkn) (Fin.castLE hkm) = (1 : Matrix (Fin k) (Fin k) F) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, L, R, Matrix.of_apply,
        Fin.val_castLE, Matrix.one_apply, Fin.ext_iff]
      split_ifs with hij
      · rw [Finset.sum_eq_single i]
        · simp [hij]
        · intro b _ hbi
          have hne : ¬ ((i : ℕ) = (b : ℕ)) := mt Fin.ext hbi.symm
          simp [hne]
        · simp
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs <;> first | omega | simp
    calc k = (1 : Matrix (Fin k) (Fin k) F).rank := by simp
      _ = ((L * R).submatrix (Fin.castLE hkn) (Fin.castLE hkm)).rank := by rw [hsub]
      _ ≤ (L * R).rank := Matrix.rank_submatrix_le _ _ _

/-- Strict real lower bound $|F|^{(n + m - k)k} / 4 < \mathrm{rankMatrixCount}(F, n, m, k)$ for
every finite field $F$ and $k \le \min\{n, m\}$. -/
theorem div_four_lt_rankMatrixCount {F : Type*} [Field F] [Fintype F] {n m k : ℕ}
    (hk : k ≤ min n m) :
    (Fintype.card F : ℝ) ^ ((n + m - k) * k) / 4 < (rankMatrixCount F n m k : ℝ) := by
  set q : ℕ := Fintype.card F
  have hkn : k ≤ n := hk.trans (Nat.min_le_left n m)
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt Fintype.one_lt_card)
  have hq1 : (1 : ℝ) < (q : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  rw [rankMatrixCount_eq, Nat.cast_mul, Nat.cast_prod, qBinom_natCast,
    cast_prod_pow_sub_pow_eq Fintype.one_lt_card hkn, ← pow_mul]
  have heuler_le : eulerQProd k (q : ℝ) ≤ ∏ i ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (n - i)) := by
    rw [eulerQProd_eq_prod_sub]
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) fun i hi ↦ ?_
    · exact (one_sub_inv_pow_pos_of_pos hq1 (by have := Finset.mem_range.mp hi; omega)).le
    · have hik : i < k := Finset.mem_range.mp hi
      linarith [pow_le_pow_of_le_one (inv_pos.mpr hq_pos).le (inv_lt_one_of_one_lt₀ hq1).le
        (by omega : k - i ≤ n - i)]
  have hrow_gt : (q : ℝ) ^ (n * k) / 4 <
      (q : ℝ) ^ (n * k) * ∏ i ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (n - i)) := by
    rw [div_eq_mul_inv, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
    exact mul_lt_mul_of_pos_left ((one_fourth_lt_eulerQProd hq2).trans_le heuler_le)
      (pow_pos hq_pos _)
  have hrow_nonneg : 0 ≤ (q : ℝ) ^ (n * k) * ∏ i ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (n - i)) :=
    (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (n * k) / 4).trans hrow_gt.le
  have hexp : (m - k) * k + n * k = (n + m - k) * k := by
    rw [← add_mul, show m - k + n = n + m - k by omega]
  calc (q : ℝ) ^ ((n + m - k) * k) / 4
      = (q : ℝ) ^ ((m - k) * k) * ((q : ℝ) ^ (n * k) / 4) := by rw [← hexp, pow_add, mul_div_assoc]
    _ < (q : ℝ) ^ ((m - k) * k) *
          ((q : ℝ) ^ (n * k) * ∏ i ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (n - i))) :=
        mul_lt_mul_of_pos_left hrow_gt (pow_pos hq_pos _)
    _ ≤ qBinom (q : ℝ) m k *
          ((q : ℝ) ^ (n * k) * ∏ i ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (n - i))) :=
        mul_le_mul_of_nonneg_right (pow_le_qBinom hkm hq1) hrow_nonneg

/-- Strict real upper bound $\mathrm{rankMatrixCount}(F, n, m, k) < 4 \, |F|^{(n + m - k)k}$ for
every finite field $F$ and $k \le \min\{n, m\}$. -/
theorem rankMatrixCount_lt_four_mul_pow {F : Type*} [Field F] [Fintype F] {n m k : ℕ}
    (hk : k ≤ min n m) :
    (rankMatrixCount F n m k : ℝ) < 4 * (Fintype.card F : ℝ) ^ ((n + m - k) * k) := by
  set q : ℕ := Fintype.card F
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt Fintype.one_lt_card)
  have hprod_nat_le : ∏ i ∈ Finset.range k, (q ^ n - q ^ i) ≤ q ^ (n * k) :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun _ _ ↦ Nat.sub_le (q ^ n) _).trans_eq
      (by rw [Finset.prod_const, Finset.card_range, pow_mul])
  have hprod_le : ((∏ i ∈ Finset.range k, (q ^ n - q ^ i) : ℕ) : ℝ) ≤ (q : ℝ) ^ (n * k) := by
    exact_mod_cast hprod_nat_le
  have hqb_lt : ((qBinom q m k : ℕ) : ℝ) < 4 * (q : ℝ) ^ ((m - k) * k) := by
    rw [qBinom_natCast]; exact qBinom_lt_four_mul_pow hkm hq2
  have hexp : (m - k) * k + n * k = (n + m - k) * k := by
    rw [← add_mul, show m - k + n = n + m - k by omega]
  rw [rankMatrixCount_eq, Nat.cast_mul]
  calc ((qBinom q m k : ℕ) : ℝ) * ((∏ i ∈ Finset.range k, (q ^ n - q ^ i) : ℕ) : ℝ)
      ≤ ((qBinom q m k : ℕ) : ℝ) * (q : ℝ) ^ (n * k) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ < (4 * (q : ℝ) ^ ((m - k) * k)) * (q : ℝ) ^ (n * k) :=
        mul_lt_mul_of_pos_right hqb_lt (pow_pos (by linarith) _)
    _ = 4 * (q : ℝ) ^ ((n + m - k) * k) := by rw [mul_assoc, ← pow_add, hexp]

/-- Strict logarithmic lower bound
$(n + m - k)k - \log_{|F|} 4 < \log_{|F|} \mathrm{rankMatrixCount}(F, n, m, k)$ for
$k \le \min\{n, m\}$. -/
theorem sub_logb_four_lt_logb_rankMatrixCount {F : Type*} [Field F] [Fintype F] {n m k : ℕ}
    (hk : k ≤ min n m) :
    ((n + m - k) * k : ℝ) - Real.logb (Fintype.card F) 4 <
      Real.logb (Fintype.card F) (rankMatrixCount F n m k : ℝ) := by
  set q : ℕ := Fintype.card F
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ ((n + m - k) * k) := pow_pos (zero_lt_one.trans hq1) _
  have hcnt_pos : (0 : ℝ) < (rankMatrixCount F n m k : ℝ) := by
    exact_mod_cast rankMatrixCount_pos hk
  have hcast : (((n + m - k) * k : ℕ) : ℝ) = ((n + m - k) * k : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n + m), Nat.cast_add]
  calc ((n + m - k) * k : ℝ) - Real.logb q 4
      = Real.logb q ((q : ℝ) ^ ((n + m - k) * k) / 4) := by
        rw [Real.logb_div hpow_pos.ne' (by norm_num), Real.logb_pow,
          Real.logb_self_eq_one hq1, mul_one, hcast]
    _ < Real.logb q (rankMatrixCount F n m k : ℝ) :=
        (Real.strictMonoOn_logb hq1) (Set.mem_Ioi.mpr (by positivity)) hcnt_pos
          (div_four_lt_rankMatrixCount hk)

/-- Non-strict logarithmic lower bound
$(n + m - k)k - \log_{|F|} 4 \le \log_{|F|} \mathrm{rankMatrixCount}(F, n, m, k)$ for
$k \le \min\{n, m\}$. -/
theorem sub_logb_four_le_logb_rankMatrixCount {F : Type*} [Field F] [Fintype F] {n m k : ℕ}
    (hk : k ≤ min n m) :
    ((n + m - k) * k : ℝ) - Real.logb (Fintype.card F) 4 ≤
      Real.logb (Fintype.card F) (rankMatrixCount F n m k : ℝ) :=
  (sub_logb_four_lt_logb_rankMatrixCount hk).le

/-- Strict logarithmic upper bound
$\log_{|F|} \mathrm{rankMatrixCount}(F, n, m, k) < (n + m - k)k + \log_{|F|} 4$ for
$k \le \min\{n, m\}$. -/
theorem logb_rankMatrixCount_lt_add_logb_four {F : Type*} [Field F] [Fintype F] {n m k : ℕ}
    (hk : k ≤ min n m) :
    Real.logb (Fintype.card F) (rankMatrixCount F n m k : ℝ) <
      ((n + m - k) * k : ℝ) + Real.logb (Fintype.card F) 4 := by
  set q : ℕ := Fintype.card F
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ ((n + m - k) * k) := pow_pos (zero_lt_one.trans hq1) _
  have hcnt_pos : (0 : ℝ) < (rankMatrixCount F n m k : ℝ) := by
    exact_mod_cast rankMatrixCount_pos hk
  have hcast : (((n + m - k) * k : ℕ) : ℝ) = ((n + m - k) * k : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n + m), Nat.cast_add]
  calc Real.logb q (rankMatrixCount F n m k : ℝ)
      < Real.logb q (4 * (q : ℝ) ^ ((n + m - k) * k)) :=
        (Real.strictMonoOn_logb hq1) hcnt_pos (Set.mem_Ioi.mpr (by positivity))
          (rankMatrixCount_lt_four_mul_pow hk)
    _ = ((n + m - k) * k : ℝ) + Real.logb q 4 := by
        rw [Real.logb_mul (by norm_num) hpow_pos.ne', Real.logb_pow,
          Real.logb_self_eq_one hq1, mul_one, hcast, add_comm]

/-- Non-strict logarithmic upper bound
$\log_{|F|} \mathrm{rankMatrixCount}(F, n, m, k) \le (n + m - k)k + \log_{|F|} 4$ for
$k \le \min\{n, m\}$. -/
theorem logb_rankMatrixCount_le_add_logb_four {F : Type*} [Field F] [Fintype F] {n m k : ℕ}
    (hk : k ≤ min n m) :
    Real.logb (Fintype.card F) (rankMatrixCount F n m k : ℝ) ≤
      ((n + m - k) * k : ℝ) + Real.logb (Fintype.card F) 4 :=
  (logb_rankMatrixCount_lt_add_logb_four hk).le

/-- Asymptotic base-$q$ logarithm of the number of $n \times m$ matrices of rank $k$ over
$\mathbb{F}_q$ as $q \to \infty$ along prime powers (for fixed $n, m, k \in \mathbb{N}$ with
$k \le \min\{n, m\}$):
$\log_q |\{M \in M_{n \times m}(\mathbb{F}_q) \mid \mathrm{rank}(M) = k\}| \to (n + m - k)k$. -/
theorem tendsto_logb_rankMatrixCount_primePow {n m k : ℕ} (hk : k ≤ min n m) :
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        Real.logb q.1 (rankMatrixCount (PrimePowField q) n m k : ℝ))
      Filter.atTop (nhds (((n + m - k) * k : ℝ))) := by
  have hlog4 := (tendsto_logb_const_atTop 4).comp tendsto_primePow_atTop
  have hlow : Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦ ((n + m - k) * k : ℝ) - Real.logb (q.1 : ℝ) 4)
      Filter.atTop (nhds (((n + m - k) * k : ℝ))) := by simpa using tendsto_const_nhds.sub hlog4
  have hhigh : Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦ ((n + m - k) * k : ℝ) + Real.logb (q.1 : ℝ) 4)
      Filter.atTop (nhds (((n + m - k) * k : ℝ))) := by simpa using tendsto_const_nhds.add hlog4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards with q
    have h := sub_logb_four_le_logb_rankMatrixCount (F := PrimePowField q) hk
    rwa [card_primePowField] at h
  · filter_upwards with q
    have h := logb_rankMatrixCount_le_add_logb_four (F := PrimePowField q) hk
    rwa [card_primePowField] at h

end RankMatrixEnumeration

end Papers.arxiv_2210_14100

end
