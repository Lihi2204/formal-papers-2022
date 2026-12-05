module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Fullwood, Arthur J. Parzygnat, "On
   quantum states over time", arXiv:2202.03607 (v1), https://arxiv.org/abs/2202.03607, DOI:
   https://doi.org/10.1098/rspa.2022.0104. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.Pi
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Finite-Dimensional Unital $C^*$-Algebras and Multi-Matrix Algebras

This module formalizes the foundational finite-dimensional unital $C^*$-algebra (multi-matrix
algebra) carriers and canonical unnormalized trace from Notation 2.1 of Fullwood and Parzygnat,
*On quantum states over time* (`arXiv:2202.03607v1`).

## Main declarations

* `Papers.arxiv_2202_03607.MultiMatrix` and `Papers.arxiv_2202_03607.MultiMatrixFin`:
  multi-matrix algebras $\mathcal{A} = \bigoplus_{x \in X} \mathbb{M}_{m_x}(\mathbb{C})$.
* `Papers.arxiv_2202_03607.projectComponent`, `Papers.arxiv_2202_03607.includeComponent`,
  `Papers.arxiv_2202_03607.blockComponent`, and `Papers.arxiv_2202_03607.multiMatrixTrace`:
  component projections $\pi_x$, inclusions $\iota_x$, matrix blocks $F_{xy}$, and the canonical
  unnormalized trace $\mathrm{tr}(\bigoplus_{x \in X} A_x) = \sum_{x \in X} \mathrm{tr}(A_x)$.
* `Papers.arxiv_2202_03607.FiniteDimCStarAlg`: finite-dimensional unital complex $C^*$-algebra
  equipped with a $^*$-algebra isomorphism to a multi-matrix algebra `MultiMatrixFin blockDim`,
  instantiated universe-polymorphically on $\mathbb{C}$, $\mathbb{M}_m(\mathbb{C})$, and
  $\bigoplus_{x \in X} \mathbb{M}_{I(x)}(\mathbb{C})$.
* `Papers.arxiv_2202_03607.algTrace`, `Papers.arxiv_2202_03607.FiniteDimCStarAlg.basis`, and
  non-degeneracy lemmas for the Hilbert–Schmidt trace pairing.

## Source correspondence

* Notation 2.1 (`mainv3.tex`, lines 590–599).
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2202_03607

/-! ### Multi-matrix algebras and canonical trace -/

/-- A finite-dimensional multi-matrix algebra
$\mathcal{A} = \bigoplus_{x \in X} \mathbb{M}_{I(x)}(\mathbb{C})$ indexed by $X$. -/
abbrev MultiMatrix {X : Type*} (I : X → Type*) : Type _ := ∀ x : X, Matrix (I x) (I x) ℂ

/-- A finite-dimensional multi-matrix algebra
$\mathcal{A} = \bigoplus_{x \in X} \mathbb{M}_{m_x}(\mathbb{C})$ with index types
$\mathrm{Fin}(m_x)$. -/
abbrev MultiMatrixFin {X : Type*} (m : X → ℕ) : Type _ := MultiMatrix (fun x ↦ Fin (m x))

section MultiMatrixOps

variable {X Y : Type*} {I : X → Type*} {J : Y → Type*}

/-- The $x$-th component $^*$-algebra projection
$\pi_x : \bigoplus_{y \in X} \mathbb{M}_{I(y)}(\mathbb{C}) \to \mathbb{M}_{I(x)}(\mathbb{C})$. -/
@[expose]
def projectComponent [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)] (x : X) :
    MultiMatrix I →⋆ₐ[ℂ] Matrix (I x) (I x) ℂ :=
  Pi.evalStarAlgHom ℂ (fun y ↦ Matrix (I y) (I y) ℂ) x

/-- Evaluating `projectComponent x` at a multi-matrix element returns its $x$-th matrix block. -/
theorem projectComponent_apply [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
    (x : X) (A : MultiMatrix I) : projectComponent x A = A x := rfl

/-- The $x$-th component $\mathbb{C}$-linear inclusion
$\iota_x : \mathbb{M}_{I(x)}(\mathbb{C}) \hookrightarrow
\bigoplus_{y \in X} \mathbb{M}_{I(y)}(\mathbb{C})$. -/
@[expose]
def includeComponent [DecidableEq X] (x : X) : Matrix (I x) (I x) ℂ →ₗ[ℂ] MultiMatrix I :=
  LinearMap.single ℂ (fun y ↦ Matrix (I y) (I y) ℂ) x

/-- Evaluating `includeComponent x M` at the same index $x$ recovers $M$. -/
@[simp, grind =]
theorem includeComponent_apply_same [DecidableEq X] (x : X) (M : Matrix (I x) (I x) ℂ) :
    includeComponent x M x = M :=
  Pi.single_eq_same (M := fun y ↦ Matrix (I y) (I y) ℂ) x M

/-- Evaluating `includeComponent x M` at a distinct index $y \ne x$ gives zero. -/
@[simp, grind =]
theorem includeComponent_apply_of_ne [DecidableEq X] {x y : X} (h : y ≠ x)
    (M : Matrix (I x) (I x) ℂ) : includeComponent x M y = 0 :=
  Pi.single_eq_of_ne (M := fun z ↦ Matrix (I z) (I z) ℂ) h M

/-- Evaluating `includeComponent x M` at index $y$ yields $M$ when $y = x$ and $0$ otherwise. -/
theorem includeComponent_apply [DecidableEq X] (x y : X) (M : Matrix (I x) (I x) ℂ) :
    includeComponent x M y = if h : y = x then h ▸ M else 0 := by
  split_ifs with h
  · subst h; exact includeComponent_apply_same y M
  · exact includeComponent_apply_of_ne h M

/-- The inclusion `includeComponent x` commutes with the star involution. -/
@[simp]
theorem star_includeComponent [DecidableEq X] (x : X) (M : Matrix (I x) (I x) ℂ) :
    star (includeComponent x M) = includeComponent x (star M) :=
  (Pi.single_star (f := fun y ↦ Matrix (I y) (I y) ℂ) x M).symm

/-- Multiplication of two elements included into the same component $x$. -/
@[simp]
theorem includeComponent_mul_same [DecidableEq X] [∀ x, Fintype (I x)] (x : X)
    (M N : Matrix (I x) (I x) ℂ) :
    includeComponent x M * includeComponent x N = includeComponent x (M * N) := by
  ext y i j
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Multiplication of two elements included into distinct components $x \ne y$ vanishes. -/
@[simp]
theorem includeComponent_mul_of_ne [DecidableEq X] [∀ x, Fintype (I x)] {x y : X} (h : x ≠ y)
    (M : Matrix (I x) (I x) ℂ) (N : Matrix (I y) (I y) ℂ) :
    includeComponent x M * includeComponent y N = 0 := by
  ext z i j
  by_cases hzx : z = x
  · subst hzx
    rw [Pi.mul_apply, includeComponent_apply_same, includeComponent_apply_of_ne h, mul_zero,
      Pi.zero_apply, Matrix.zero_apply]
  · rw [Pi.mul_apply, includeComponent_apply_of_ne hzx, zero_mul, Pi.zero_apply,
      Matrix.zero_apply]

/-- Every multi-matrix element decomposes as the sum of its included components. -/
theorem sum_includeComponent [Fintype X] [DecidableEq X] (A : MultiMatrix I) :
    ∑ x : X, includeComponent x (A x) = A := by
  ext y i j
  rw [Finset.sum_apply, Finset.sum_eq_single y]
  · simp
  · intro x _ hxy; simp [Ne.symm hxy]
  · intro hy; exact False.elim (hy (Finset.mem_univ y))

/-- The $(x, y)$ matrix block $F_{xy} : \mathbb{M}_{J(y)}(\mathbb{C}) \to
\mathbb{M}_{I(x)}(\mathbb{C})$ of a linear map $F$, defined as $\pi_x \circ F \circ \iota_y$. -/
@[expose]
def blockComponent [DecidableEq Y] (F : MultiMatrix J →ₗ[ℂ] MultiMatrix I) (x : X) (y : Y) :
    Matrix (J y) (J y) ℂ →ₗ[ℂ] Matrix (I x) (I x) ℂ :=
  LinearMap.proj x ∘ₗ F ∘ₗ includeComponent y

/-- Applying `blockComponent F x y` to $M$ evaluates $F(\iota_y(M))$ at component $x$. -/
theorem blockComponent_apply [DecidableEq Y] (F : MultiMatrix J →ₗ[ℂ] MultiMatrix I)
    (x : X) (y : Y) (M : Matrix (J y) (J y) ℂ) :
    blockComponent F x y M = F (includeComponent y M) x := rfl

/-- The canonical unnormalized trace
$\mathrm{tr} : \bigoplus_{x \in X} \mathbb{M}_{I(x)}(\mathbb{C}) \to \mathbb{C}$ given by
$\mathrm{tr}(\bigoplus_{x \in X} A_x) = \sum_{x \in X} \mathrm{tr}(A_x)$. -/
@[expose]
def multiMatrixTrace [Fintype X] [∀ x, Fintype (I x)] : MultiMatrix I →ₗ[ℂ] ℂ where
  toFun A := ∑ x : X, (A x).trace
  map_add' A B := by simp only [Pi.add_apply, Matrix.trace_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Pi.smul_apply, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]

/-- Evaluating `multiMatrixTrace` sums the matrix traces of all components. -/
theorem multiMatrixTrace_apply [Fintype X] [∀ x, Fintype (I x)] (A : MultiMatrix I) :
    multiMatrixTrace A = ∑ x : X, (A x).trace := rfl

/-- The canonical multi-matrix trace on a single included component equals the matrix trace. -/
@[simp, grind =]
theorem multiMatrixTrace_includeComponent [Fintype X] [DecidableEq X] [∀ x, Fintype (I x)]
    (x : X) (M : Matrix (I x) (I x) ℂ) :
    multiMatrixTrace (includeComponent x M) = M.trace := by
  rw [multiMatrixTrace_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hyx; simp [hyx]
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

/-- The trace of the identity matrix $\mathds{1}_{m_x}$ in component $x$ equals $m_x$. -/
theorem multiMatrixTrace_includeComponent_one [Fintype X] [DecidableEq X]
    [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)] (x : X) :
    multiMatrixTrace (includeComponent x (1 : Matrix (I x) (I x) ℂ)) =
      (Fintype.card (I x) : ℂ) := by
  rw [multiMatrixTrace_includeComponent, Matrix.trace_one]

/-- The trace of the unit $1_{\mathcal{A}}$ in $\bigoplus_{x \in X} \mathbb{M}_{m_x}(\mathbb{C})$
equals $\sum_{x \in X} m_x$, the dimension of the underlying Hilbert space. -/
theorem multiMatrixTrace_one [Fintype X] [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)] :
    multiMatrixTrace (1 : MultiMatrix I) = ∑ x : X, (Fintype.card (I x) : ℂ) := by
  simp [multiMatrixTrace_apply]

/-- Specialization of `multiMatrixTrace_one` to `MultiMatrixFin m`:
$\mathrm{tr}(1_{\mathcal{A}}) = \sum_{x \in X} m_x$. -/
theorem multiMatrixTrace_one_fin [Fintype X] (m : X → ℕ) :
    multiMatrixTrace (1 : MultiMatrixFin m) = ∑ x : X, (m x : ℂ) := by
  simp [multiMatrixTrace_apply]

/-- Cyclicity of the canonical multi-matrix trace: $\mathrm{tr}(AB) = \mathrm{tr}(BA)$. -/
theorem multiMatrixTrace_mul_comm [Fintype X] [∀ x, Fintype (I x)] (A B : MultiMatrix I) :
    multiMatrixTrace (A * B) = multiMatrixTrace (B * A) := by
  simp only [multiMatrixTrace_apply, Pi.mul_apply]
  exact Finset.sum_congr rfl fun x _ ↦ Matrix.trace_mul_comm (A x) (B x)

/-- Star-preservation of the canonical multi-matrix trace:
$\mathrm{tr}(A^\dagger) = \overline{\mathrm{tr}(A)}$. -/
theorem multiMatrixTrace_star [Fintype X] [∀ x, Fintype (I x)] (A : MultiMatrix I) :
    multiMatrixTrace (star A) = star (multiMatrixTrace A) := by
  rw [multiMatrixTrace_apply, multiMatrixTrace_apply, star_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Matrix.trace_conjTranspose (A x)

end MultiMatrixOps

/-! ### Standard matrix-unit trace identities -/

/-- Trace of the product of standard matrix units:
$\mathrm{tr}((E_{ij})^\dagger E_{kl}) = \delta_{(i,j),(k,l)}$. -/
theorem trace_conjTranspose_single_mul_single {m : Type*} [Fintype m] [DecidableEq m]
    (p q : m × m) :
    ((Matrix.single p.1 p.2 (1 : ℂ))ᴴ * Matrix.single q.1 q.2 (1 : ℂ)).trace =
      if p = q then 1 else 0 := by
  rw [Matrix.conjTranspose_single, star_one]
  by_cases h1 : p.1 = q.1
  · rw [h1, Matrix.single_mul_single_same, mul_one]
    by_cases h2 : p.2 = q.2
    · have hpq : p = q := Prod.ext h1 h2
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpq)), h2, Matrix.trace,
        Matrix.diag_single_same]
      simp
    · have hpq : p ≠ q := fun h ↦ h2 (congrArg Prod.snd h)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq h)), Matrix.trace,
        Matrix.diag_single_of_ne p.2 q.2 1 h2]
      simp
  · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq h))]
    have hzero : Matrix.single p.2 p.1 (1 : ℂ) * Matrix.single q.1 q.2 (1 : ℂ) = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : p.1 = k
      · have hne : q.1 ≠ k := fun h ↦ h1 (hk.trans h.symm)
        simp [Matrix.single_apply, hne]
      · simp [Matrix.single_apply, hk]
    rw [hzero, Matrix.trace_zero]

/-- Trace of $(E_{ij})^\dagger M$ recovers the $(i, j)$ entry $M_{ij}$ of $M$. -/
theorem trace_conjTranspose_single_mul {m : Type*} [Fintype m] [DecidableEq m]
    (i j : m) (M : Matrix m m ℂ) :
    ((Matrix.single i j (1 : ℂ))ᴴ * M).trace = M i j := by
  rw [Matrix.conjTranspose_single, star_one, Matrix.trace, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    rw [Matrix.diag_apply, Matrix.single_mul_apply_of_ne (1 : ℂ) j i k k hkj M]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Reindexing a square matrix by an equivalence preserves its trace. -/
theorem trace_matrix_reindex {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (M : Matrix m m ℂ) : (Matrix.reindex e e M).trace = M.trace := by
  rw [Matrix.trace, Matrix.trace]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private theorem sum_multiMatrixTrace_star_single_smul {k : ℕ} {d : Fin k → ℕ}
    (M : MultiMatrixFin d) :
    (∑ p : Σ x : Fin k, Fin (d x) × Fin (d x),
      multiMatrixTrace
        (star (includeComponent (I := fun x ↦ Fin (d x)) p.1
          (Matrix.single p.2.1 p.2.2 (1 : ℂ))) * M) •
        includeComponent (I := fun x ↦ Fin (d x)) p.1 (Matrix.single p.2.1 p.2.2 (1 : ℂ))) = M := by
  rw [Fintype.sum_sigma]
  conv_rhs => rw [← sum_includeComponent M]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hMx : M x = ∑ i : Fin (d x), ∑ j : Fin (d x), Matrix.single i j (M x i j) :=
    Matrix.matrix_eq_sum_single (M x)
  conv_rhs => rw [hMx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul :
      star (includeComponent (I := fun y ↦ Fin (d y)) x (Matrix.single i j (1 : ℂ))) * M =
        includeComponent (I := fun y ↦ Fin (d y)) x ((Matrix.single i j (1 : ℂ))ᴴ * M x) := by
    ext y r s
    by_cases hyx : y = x
    · subst hyx
      simp only [Pi.mul_apply, star_includeComponent, includeComponent_apply_same]
      rfl
    · simp [hyx]
  rw [hmul, multiMatrixTrace_includeComponent, trace_conjTranspose_single_mul,
    ← LinearMap.map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-! ### Finite-dimensional unital $C^*$-algebra carrier class -/

/-- A finite-dimensional unital complex $C^*$-algebra (multi-matrix algebra), characterized as a
unital complex $^*$-algebra equipped with a $^*$-algebra isomorphism to a finite direct sum of
complex matrix algebras $\bigoplus_{x \in \mathrm{Fin}\,k} \mathbb{M}_{d_x}(\mathbb{C})$. -/
class FiniteDimCStarAlg (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] where
  /-- Number of matrix blocks in the multi-matrix decomposition. -/
  numBlocks : ℕ
  /-- Size $d_x$ of each matrix block $\mathbb{M}_{d_x}(\mathbb{C})$. -/
  blockDim : Fin numBlocks → ℕ
  /-- $^*$-algebra isomorphism identifying $A$ with $\bigoplus_x \mathbb{M}_{d_x}(\mathbb{C})$. -/
  equivMultiMatrix : A ≃⋆ₐ[ℂ] MultiMatrixFin blockDim

namespace FiniteDimCStarAlg

/-- Finite index type for the canonical matrix-unit basis of $A$. -/
abbrev Idx (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A] :
    Type :=
  Σ x : Fin (numBlocks (A := A)), Fin (blockDim (A := A) x) × Fin (blockDim (A := A) x)

section Derived

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]

/-- Canonical matrix-unit basis $\{e_\alpha\}_{\alpha \in \mathrm{Idx}\,A}$ of $A$, obtained by
transporting the standard matrix units of `MultiMatrixFin blockDim` along `equivMultiMatrix`. -/
def basis (α : Idx A) : A :=
  equivMultiMatrix.symm
    (includeComponent (I := fun x ↦ Fin (blockDim (A := A) x)) α.1
      (Matrix.single α.2.1 α.2.2 1))

/-- Involution on matrix-unit indices sending $(x, i, j) \mapsto (x, j, i)$. -/
def swapIdx : Idx A ≃ Idx A where
  toFun p := ⟨p.1, p.2.2, p.2.1⟩
  invFun p := ⟨p.1, p.2.2, p.2.1⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

/-- Canonical unnormalized trace $\mathrm{tr} : A \to_{\mathbb{C}} \mathbb{C}$, defined by
pulling back `multiMatrixTrace` along `equivMultiMatrix`. -/
@[expose]
def algTrace : A →ₗ[ℂ] ℂ :=
  multiMatrixTrace ∘ₗ (equivMultiMatrix (A := A)).toAlgEquiv.toLinearMap

/-- Unfolding lemma for `algTrace`. -/
theorem algTrace_def (a : A) : algTrace a = multiMatrixTrace (equivMultiMatrix a) := rfl

/-- The star of a matrix-unit basis element $e_\alpha$ is $e_{\mathrm{swapIdx}(\alpha)}$. -/
theorem star_basis (α : Idx A) : star (basis α) = basis (swapIdx α) := by
  unfold basis swapIdx
  simp only [Equiv.coe_fn_mk, ← map_star, star_includeComponent]
  congr 2
  change (Matrix.single α.2.1 α.2.2 (1 : ℂ))ᴴ = Matrix.single α.2.2 α.2.1 1
  rw [Matrix.conjTranspose_single, star_one]

/-- Cyclicity of the canonical trace: $\mathrm{tr}(ab) = \mathrm{tr}(ba)$. -/
theorem algTrace_mul_comm (a b : A) : algTrace (a * b) = algTrace (b * a) := by
  simp only [algTrace_def, map_mul]
  exact multiMatrixTrace_mul_comm _ _

/-- Star-preservation of the canonical trace:
$\mathrm{tr}(a^\dagger) = \overline{\mathrm{tr}(a)}$. -/
theorem algTrace_star (a : A) : algTrace (star a) = star (algTrace a) := by
  simp only [algTrace_def, map_star]
  exact multiMatrixTrace_star _

/-- Orthonormality of the matrix-unit basis under the Hilbert–Schmidt trace pairing:
$\mathrm{tr}(e_\alpha^\dagger e_\beta) = \delta_{\alpha \beta}$. -/
theorem algTrace_star_basis_mul_basis (α β : Idx A) :
    algTrace (star (basis α) * basis β) = if α = β then 1 else 0 := by
  rcases α with ⟨x, i, j⟩
  rcases β with ⟨y, k, l⟩
  simp only [algTrace_def, basis, map_mul, map_star, StarAlgEquiv.apply_symm_apply,
    star_includeComponent]
  by_cases hxy : x = y
  · subst hxy
    rw [includeComponent_mul_same, multiMatrixTrace_includeComponent]
    change ((Matrix.single i j (1 : ℂ))ᴴ * Matrix.single k l (1 : ℂ)).trace =
      if (⟨x, (i, j)⟩ : Idx A) = ⟨x, (k, l)⟩ then 1 else 0
    rw [trace_conjTranspose_single_mul_single (i, j) (k, l)]
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
  · rw [includeComponent_mul_of_ne hxy, map_zero]
    symm
    rw [ite_eq_right_iff]
    intro h
    exact False.elim (hxy (congrArg Sigma.fst h))

/-- Completeness / dual-basis expansion
$a = \sum_\alpha \mathrm{tr}(e_\alpha^\dagger a) e_\alpha$. -/
theorem sum_algTrace_star_basis_smul (a : A) :
    ∑ α : Idx A, algTrace (star (basis α) * a) • basis α = a := by
  apply EquivLike.injective (equivMultiMatrix (A := A))
  rw [map_sum]
  have hterm : ∀ α : Idx A,
      equivMultiMatrix (algTrace (star (basis α) * a) • basis α) =
        multiMatrixTrace
          (star (includeComponent (I := fun x ↦ Fin (blockDim (A := A) x)) α.1
            (Matrix.single α.2.1 α.2.2 (1 : ℂ))) * equivMultiMatrix a) •
          includeComponent (I := fun x ↦ Fin (blockDim (A := A) x)) α.1
            (Matrix.single α.2.1 α.2.2 (1 : ℂ)) := fun α ↦ by
    rw [map_smul, algTrace_def, map_mul, map_star, basis, StarAlgEquiv.apply_symm_apply]
  simp_rw [hterm]
  exact sum_multiMatrixTrace_star_single_smul (equivMultiMatrix a)

end Derived

end FiniteDimCStarAlg

export FiniteDimCStarAlg (Idx basis swapIdx algTrace algTrace_def star_basis algTrace_mul_comm
  algTrace_star algTrace_star_basis_mul_basis sum_algTrace_star_basis_smul)

section FiniteDimCStarAlgLemmas

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]

/-- Expansion of $a \in A$ in the conjugate basis $\{e_\alpha^\dagger\}$:
$a = \sum_\alpha \mathrm{tr}(e_\alpha a) e_\alpha^\dagger$. -/
theorem sum_algTrace_basis_smul_star_basis (a : A) :
    ∑ α : Idx A, algTrace (basis α * a) • star (basis α) = a := by
  have h1 := sum_algTrace_star_basis_smul a
  rw [← (swapIdx (A := A)).sum_comp] at h1
  convert h1 using 2 with α
  have hstar : star (basis ((swapIdx (A := A)) α)) = basis α := by rw [← star_basis, star_star]
  rw [hstar, star_basis]

/-- Cyclically permuted expansion of $a \in A$ in the conjugate basis:
$a = \sum_\alpha \mathrm{tr}(a e_\alpha) e_\alpha^\dagger$. -/
theorem sum_algTrace_mul_basis_smul_star_basis (a : A) :
    ∑ α : Idx A, algTrace (a * basis α) • star (basis α) = a := by
  simp_rw [algTrace_mul_comm a (basis _)]
  exact sum_algTrace_basis_smul_star_basis a

/-- Cyclically permuted expansion of $a \in A$ in the standard basis:
$a = \sum_\alpha \mathrm{tr}(a e_\alpha^\dagger) e_\alpha$. -/
theorem sum_algTrace_mul_star_basis_smul_basis (a : A) :
    ∑ α : Idx A, algTrace (a * star (basis α)) • basis α = a := by
  simp_rw [algTrace_mul_comm a (star (basis _))]
  exact sum_algTrace_star_basis_smul a

/-- Orthonormality of the matrix-unit basis in the form
$\mathrm{tr}(e_\alpha e_\beta^\dagger) = \delta_{\alpha \beta}$. -/
theorem algTrace_basis_mul_star_basis (α β : Idx A) :
    algTrace (basis α * star (basis β)) = if α = β then 1 else 0 := by
  rw [algTrace_mul_comm, algTrace_star_basis_mul_basis]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · rfl

/-- Left non-degeneracy of the canonical trace: if $\mathrm{tr}(x a_1) = \mathrm{tr}(x a_2)$ for
all $x \in A$, then $a_1 = a_2$. -/
theorem eq_of_forall_algTrace_mul_left_eq {a₁ a₂ : A}
    (h : ∀ x : A, algTrace (x * a₁) = algTrace (x * a₂)) : a₁ = a₂ := by
  rw [← sum_algTrace_star_basis_smul a₁, ← sum_algTrace_star_basis_smul a₂]
  simp_rw [h]

/-- Right non-degeneracy of the canonical trace: if $\mathrm{tr}(a_1 x) = \mathrm{tr}(a_2 x)$ for
all $x \in A$, then $a_1 = a_2$. -/
theorem eq_of_forall_algTrace_mul_right_eq {a₁ a₂ : A}
    (h : ∀ x : A, algTrace (a₁ * x) = algTrace (a₂ * x)) : a₁ = a₂ := by
  apply eq_of_forall_algTrace_mul_left_eq
  intro x
  rw [algTrace_mul_comm x a₁, algTrace_mul_comm x a₂, h]

end FiniteDimCStarAlgLemmas

/-! ### Canonical instances of `FiniteDimCStarAlg` -/

/-- Matrix reindexing upgraded to a $^*$-algebra isomorphism
$\mathbb{M}_m(\mathbb{C}) \simeq_{\star\text{-alg}} \mathbb{M}_n(\mathbb{C})$. -/
@[expose]
def matrixReindexStarAlgEquiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) : Matrix m m ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ :=
  StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ e) (fun M ↦ by
    ext i j
    simp [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply])

/-- Canonical `FiniteDimCStarAlg` instance on $\mathbb{C}$. -/
instance instFiniteDimCStarAlgComplex : FiniteDimCStarAlg ℂ where
  numBlocks := 1
  blockDim _ := 1
  equivMultiMatrix :=
    { toFun := fun z _ ↦ Matrix.of fun _ _ ↦ z
      invFun := fun M ↦ M 0 0 0
      left_inv := fun _ ↦ rfl
      right_inv := fun M ↦ by
        ext x i j
        have hx : x = 0 := Subsingleton.elim x 0
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hx; subst hi; subst hj; rfl
      map_mul' := fun a b ↦ by ext x i j; simp [Matrix.mul_apply]
      map_add' := fun a b ↦ by ext x i j; rfl
      map_smul' := fun c a ↦ by ext x i j; rfl
      map_star' := fun z ↦ by ext x i j; simp }

/-- The canonical trace on $\mathbb{C}$ is the identity map. -/
@[simp, grind =]
theorem algTrace_complex_apply (z : ℂ) : algTrace z = z := by
  rw [algTrace_def, multiMatrixTrace_apply]
  change ∑ x : Fin 1, (Matrix.of (fun _ _ : Fin 1 ↦ z)).trace = z
  simp [Matrix.trace]

/-- Canonical universe-polymorphic `FiniteDimCStarAlg` instance on the matrix algebra
$\mathbb{M}_m(\mathbb{C})$. -/
instance instFiniteDimCStarAlgMatrix {m : Type*} [Fintype m] [DecidableEq m] :
    FiniteDimCStarAlg (Matrix m m ℂ) where
  numBlocks := 1
  blockDim _ := Fintype.card m
  equivMultiMatrix :=
    { toFun := fun M _ ↦ matrixReindexStarAlgEquiv (Fintype.equivFin m) M
      invFun := fun A ↦ (matrixReindexStarAlgEquiv (Fintype.equivFin m)).symm (A 0)
      left_inv := fun M ↦ (matrixReindexStarAlgEquiv (Fintype.equivFin m)).symm_apply_apply M
      right_inv := fun A ↦ by
        ext x i j
        have hx : x = 0 := Subsingleton.elim x 0
        subst hx
        exact congrFun (congrFun
          ((matrixReindexStarAlgEquiv (Fintype.equivFin m)).apply_symm_apply (A 0)) i) j
      map_mul' := fun M N ↦ by
        ext x i j
        exact congrFun (congrFun
          (map_mul (matrixReindexStarAlgEquiv (Fintype.equivFin m)) M N) i) j
      map_add' := fun M N ↦ by
        ext x i j
        exact congrFun (congrFun
          (map_add (matrixReindexStarAlgEquiv (Fintype.equivFin m)) M N) i) j
      map_smul' := fun c M ↦ by
        ext x i j
        exact congrFun (congrFun
          (map_smul (matrixReindexStarAlgEquiv (Fintype.equivFin m)) c M) i) j
      map_star' := fun M ↦ by
        ext x i j
        exact congrFun (congrFun
          (map_star (matrixReindexStarAlgEquiv (Fintype.equivFin m)) M) i) j }

/-- The canonical trace on $\mathbb{M}_m(\mathbb{C})$ is the standard matrix trace. -/
@[simp, grind =]
theorem algTrace_matrix_apply {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) :
    algTrace M = M.trace := by
  rw [algTrace_def, multiMatrixTrace_apply]
  change ∑ _ : Fin 1, (Matrix.reindex (Fintype.equivFin m) (Fintype.equivFin m) M).trace = M.trace
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  exact trace_matrix_reindex (Fintype.equivFin m) M

/-- Canonical universe-polymorphic `FiniteDimCStarAlg` instance on a multi-matrix algebra
$\bigoplus_{x \in X} \mathbb{M}_{I(x)}(\mathbb{C})$. -/
instance instFiniteDimCStarAlgMultiMatrix {X : Type*} {I : X → Type*}
    [Fintype X] [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)] :
    FiniteDimCStarAlg (MultiMatrix I) where
  numBlocks := Fintype.card X
  blockDim k := Fintype.card (I ((Fintype.equivFin X).symm k))
  equivMultiMatrix :=
    { toFun := fun A k ↦
        matrixReindexStarAlgEquiv (Fintype.equivFin (I ((Fintype.equivFin X).symm k)))
          (A ((Fintype.equivFin X).symm k))
      invFun := fun B x ↦
        ((matrixReindexStarAlgEquiv (Fintype.equivFin _)).symm (B (Fintype.equivFin X x))).reindex
          (Equiv.cast (congrArg I ((Fintype.equivFin X).symm_apply_apply x)))
          (Equiv.cast (congrArg I ((Fintype.equivFin X).symm_apply_apply x)))
      left_inv := fun A ↦ by
        funext x
        have h : (Fintype.equivFin X).symm (Fintype.equivFin X x) = x :=
          (Fintype.equivFin X).symm_apply_apply x
        change ((matrixReindexStarAlgEquiv (Fintype.equivFin _)).symm
          (matrixReindexStarAlgEquiv (Fintype.equivFin _)
            (A ((Fintype.equivFin X).symm (Fintype.equivFin X x))))).reindex
          (Equiv.cast (congrArg I h)) (Equiv.cast (congrArg I h)) = A x
        rw [StarAlgEquiv.symm_apply_apply]
        revert h
        generalize (Fintype.equivFin X).symm (Fintype.equivFin X x) = y
        rintro rfl
        ext i j
        rfl
      right_inv := fun B ↦ by
        funext k
        have h1 : (Fintype.equivFin X) ((Fintype.equivFin X).symm k) = k :=
          (Fintype.equivFin X).apply_symm_apply k
        have h2 : (Fintype.equivFin X).symm
            ((Fintype.equivFin X) ((Fintype.equivFin X).symm k)) =
            (Fintype.equivFin X).symm k :=
          (Fintype.equivFin X).symm_apply_apply ((Fintype.equivFin X).symm k)
        change matrixReindexStarAlgEquiv (Fintype.equivFin _)
            (((matrixReindexStarAlgEquiv (Fintype.equivFin _)).symm
              (B ((Fintype.equivFin X) ((Fintype.equivFin X).symm k)))).reindex
              (Equiv.cast (congrArg I h2)) (Equiv.cast (congrArg I h2))) = B k
        revert h2
        rw [h1]
        intro h2
        have hcast : ∀ M : Matrix (I ((Fintype.equivFin X).symm k))
            (I ((Fintype.equivFin X).symm k)) ℂ,
            M.reindex (Equiv.cast (congrArg I h2)) (Equiv.cast (congrArg I h2)) = M := fun M ↦ by
          ext i j; rfl
        rw [hcast, StarAlgEquiv.apply_symm_apply]
      map_mul' := fun A B ↦ by
        funext k
        exact map_mul (matrixReindexStarAlgEquiv (Fintype.equivFin _))
          (A ((Fintype.equivFin X).symm k)) (B ((Fintype.equivFin X).symm k))
      map_add' := fun A B ↦ by
        funext k
        exact map_add (matrixReindexStarAlgEquiv (Fintype.equivFin _))
          (A ((Fintype.equivFin X).symm k)) (B ((Fintype.equivFin X).symm k))
      map_smul' := fun c A ↦ by
        funext k
        exact map_smul (matrixReindexStarAlgEquiv (Fintype.equivFin _)) c
          (A ((Fintype.equivFin X).symm k))
      map_star' := fun A ↦ by
        funext k
        exact map_star (matrixReindexStarAlgEquiv (Fintype.equivFin _))
          (A ((Fintype.equivFin X).symm k)) }

/-- The canonical trace on `MultiMatrix I` is `multiMatrixTrace`. -/
@[simp, grind =]
theorem algTrace_multiMatrix_apply {X : Type*} {I : X → Type*}
    [Fintype X] [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
    (A : MultiMatrix I) : algTrace A = multiMatrixTrace A := by
  rw [algTrace_def, multiMatrixTrace_apply, multiMatrixTrace_apply]
  refine Fintype.sum_equiv (Fintype.equivFin X).symm _ _ fun k ↦ ?_
  change (Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _)
    (A ((Fintype.equivFin X).symm k))).trace = (A ((Fintype.equivFin X).symm k)).trace
  exact trace_matrix_reindex _ _

end Papers.arxiv_2202_03607
